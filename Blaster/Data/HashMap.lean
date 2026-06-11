import Lean

namespace Blaster.Data.HashMap

structure HashMap (α : Type u) (β : Type v) [BEq α] [Hashable α] where
  /-- Per-slot control byte: `0` = empty, otherwise `0x80 ||| top 7 bits
      of the scrambled hash of the key stored in the same slot.
      `ctrl.size` is always a power of two ≥ 8. -/
  ctrl : ByteArray
  /-- Interleaved entries: key of slot `i` at `2i`, value at `2i + 1`,
      both `unsafeCast` to `NonScalar`. Either empty (before the first
      `insert`) or of size `2 * ctrl.size`, with unoccupied pairs
      holding an arbitrary placeholder (the first key ever inserted). -/
  slots : Array NonScalar
  /-- Number of entries stored. -/
  size : Nat

namespace HashMap
variable {α : Type u} {β : Type v} [BEq α] [Hashable α]

/-- Fold the high 32 bits of the hash into the low bits (see
    `Bench.HashSet.scramble`). -/
@[always_inline, inline] private def scramble (h : UInt64) : UInt64 :=
  h ^^^ (h >>> 32)

/-- Control byte for an occupied slot: tag bit + top 7 bits of the
    (scrambled) hash. -/
@[always_inline, inline] private def fragOf (h : UInt64) : UInt8 :=
  (h >>> 57).toUInt8 ||| 0x80

/-- 4096 zero bytes, built once per program run (a closed term). -/
private def zeroChunk : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 4096
  for _ in [0:4096] do
    b := b.push 0
  return b

/-- An all-zero control array of `n` bytes in a **single allocation**:
    reserve the full capacity, then `memcpy` the static zero chunk in.
    (The previous doubling `b ++ b` build allocated log₂ n intermediate
    arrays per table creation/resize.) -/
private def zeroBytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut k := 0
  while k < n do
    b := zeroChunk.copySlice 0 b k (min 4096 (n - k)) false
    k := k + 4096
  return b

/-- Create an empty map. The real capacity is the next power of two `≥ max capacity 8`. -/
def emptyWithCapacity (capacity : Nat := 8) : HashMap α β :=
  ⟨zeroBytes (Nat.nextPowerOfTwo (max capacity 8)), #[], 0⟩

instance : EmptyCollection (HashMap α β) := ⟨emptyWithCapacity⟩
instance : Inhabited (HashMap α β) := ⟨∅⟩

/-! ## Lookups -/

@[specialize] private unsafe def containsImpl (m : HashMap α β) (a : α) : Bool :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := m.ctrl.usize - 1
  let rec go (i : USize) : Bool :=
    let c := m.ctrl.uget i lcProof
    if c == 0 then
      false
    else if c == frag then
      let x : α := unsafeCast (m.slots.uget (i <<< 1) lcProof)
      if ptrEq x a || x == a then true
      else go ((i + 1) &&& mask)
    else
      go ((i + 1) &&& mask)
  go (h.toUSize &&& mask)

/-- `O(1)` expected; touches only the control array and the key half of
    the probed pair. -/
@[inline] def contains (m : HashMap α β) (a : α) : Bool :=
  unsafe containsImpl m a

@[specialize] private unsafe def getDImpl (m : HashMap α β) (a : α) (fallback : β) : β :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := m.ctrl.usize - 1
  let rec go (i : USize) : β :=
    let c := m.ctrl.uget i lcProof
    if c == 0 then
      fallback
    else if c == frag then
      let x : α := unsafeCast (m.slots.uget (i <<< 1) lcProof)
      if ptrEq x a || x == a then
        -- the value shares the key's cache line 75% of the time
        unsafeCast (m.slots.uget ((i <<< 1) + 1) lcProof)
      else go ((i + 1) &&& mask)
    else
      go ((i + 1) &&& mask)
  go (h.toUSize &&& mask)

/-- Value for `a`, or `fallback` if absent. `O(1)` expected and
    allocation-free (unlike `get?`, which boxes the result in `some`).

    Declared via `@[implemented_by]` because the `unsafe` term wrapper
    requires `Nonempty` of the closed function type, which is not
    synthesizable for a bare `β` result. Safe code cannot decode the
    untyped slots, so no faithful safe model exists either; the model
    body is a stub and only `getDImpl` is ever executed. -/
@[implemented_by getDImpl]
def getD (_m : HashMap α β) (_a : α) (fallback : β) : β :=
  fallback

@[always_inline, inline, specialize] private unsafe def get?Impl (m : HashMap α β) (a : α) : Option β :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := m.ctrl.usize - 1
  let rec go (i : USize) : Option β :=
    let c := m.ctrl.uget i lcProof
    if c == 0 then
      none
    else if c == frag then
      let x : α := unsafeCast (m.slots.uget (i <<< 1) lcProof)
      if ptrEq x a || x == a then some (unsafeCast (m.slots.uget ((i <<< 1) + 1) lcProof))
      else go ((i + 1) &&& mask)
    else
      go ((i + 1) &&& mask)
  go (h.toUSize &&& mask)

/-- Value for `a`, if present. `O(1)` expected. -/
@[always_inline, inline] def get? (m : HashMap α β) (a : α) : Option β :=
  unsafe get?Impl m a

/-! ## `insert` -/

/-- Rehash into a table of 4× the capacity (see `Bench.HashSet.growImpl`
    for why ×4). `filler` (any key) initializes the unoccupied pairs of
    the new `slots` array. Stored control bytes are reused. -/
@[specialize] private unsafe def growImpl
    (ctrl : ByteArray) (slots : Array NonScalar) (size : Nat) (filler : α) : HashMap α β :=
  let newCap := ctrl.size * 4
  let mask := newCap.toUSize - 1
  let rec findEmpty (nctrl : ByteArray) (j : USize) : USize :=
    if nctrl.uget j lcProof == 0 then j else findEmpty nctrl ((j + 1) &&& mask)
  let rec copy (i : Nat) (nctrl : ByteArray) (nslots : Array NonScalar) : HashMap α β :=
    if i < ctrl.size then
      let c := ctrl.uget i.toUSize lcProof
      if c == 0 then
        copy (i + 1) nctrl nslots
      else
        let k := i.toUSize <<< 1
        let x : α := unsafeCast (slots.uget k lcProof)
        let v := slots.uget (k + 1) lcProof
        let j := findEmpty nctrl ((scramble (hash x)).toUSize &&& mask)
        let l := j <<< 1
        copy (i + 1) (nctrl.uset j c lcProof)
          ((nslots.uset l (unsafeCast x) lcProof).uset (l + 1) v lcProof)
    else
      ⟨nctrl, nslots, size⟩
  copy 0 (zeroBytes newCap) (Array.replicate (newCap * 2) (unsafeCast filler))

/-- Mutation step of `insertImpl`, applied to the read-only probe's
    outcome `r` (see `insertImpl` for the encoding): at most one
    copy-on-write per array even when the map is shared, and exactly one
    record (re)construction. A separate definition rather than the tail
    of `insertImpl` because the kernel hits its recursion limit when a
    `let rec` result is used as a `uset` index in the same definition
    body; as a plain parameter it typechecks instantly. -/
@[specialize] private unsafe def insertFinish
    (m : HashMap α β) (a : α) (b : β) (frag : UInt8) (szu cap r : USize) (insertIfNew := false) : HashMap α β :=
  if r ≥ cap then
    if insertIfNew then
      -- key already present: return untouched
      m
    else
      let ⟨ctrl, slots, size⟩ := m
      -- key already present: replace the value (`Std.HashMap.insert` semantics)
      let i := r - cap
      ⟨ctrl, slots.uset ((i <<< 1) + 1) (unsafeCast b) lcProof, size⟩
  else
    let ⟨ctrl, slots, size⟩ := m
    -- first insert: materialize the pair array, with `a` filling both halves
    let slots := if slots.isEmpty then Array.replicate (ctrl.size * 2) (unsafeCast a) else slots
    let ctrl := ctrl.uset r frag lcProof
    let k := r <<< 1
    -- the two stores share a cache line 75% of the time
    let slots := slots.uset k (unsafeCast a) lcProof
    let slots := slots.uset (k + 1) (unsafeCast b) lcProof
    -- grow when load factor > 3/4
    if szu * 4 > cap * 3 then
      growImpl ctrl slots (size + 1) a
    else
      ⟨ctrl, slots, size + 1⟩

@[specialize] private unsafe def insertImpl (m : HashMap α β) (a : α) (b : β) (insertIfNew := false) : HashMap α β :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := m.ctrl.usize - 1
  -- new size and capacity as USize, for a machine-arithmetic load check
  let szu := m.size.toUSize + 1
  let cap := mask + 1
  -- Read-only probe: borrows `m`, allocates nothing, touches no
  -- refcounts. Outcome encoding (slot indices are < `cap`): `i` =
  -- insert into empty slot `i`; `cap + i` = key found at `i`.
  -- (An earlier version threaded the whole record through the loop to
  -- enable reset/reuse — optimal when the map is exclusively owned, but
  -- on a *shared* map it allocated a fresh record and inc/dec'd all
  -- fields on every probe step.)
  let rec probe (i : USize) : USize :=
    let c := m.ctrl.uget i lcProof
    if c == 0 then
      i
    else if c == frag then
      let x : α := unsafeCast (m.slots.uget (i <<< 1) lcProof)
      if ptrEq x a || x == a then cap + i
      else probe ((i + 1) &&& mask)
    else
      probe ((i + 1) &&& mask)
  insertFinish m a b frag szu cap (probe (h.toUSize &&& mask)) insertIfNew

/-- Insert the entry `a ↦ b`; if `a` is already present its value is
    replaced. `O(1)` amortized expected. In-place when used linearly. -/
@[inline] def insert (m : HashMap α β) (a : α) (b : β) : HashMap α β :=
  unsafe insertImpl m a b

/-- Insert the entry `a ↦ b` only if `a` is NOT already present.
    `O(1)` amortized expected. In-place when used linearly. -/
@[inline] def insertIfNew (m : HashMap α β) (a : α) (b : β) : HashMap α β :=
  unsafe insertImpl m a b (insertIfNew := true)

/-! ## Diagnostics -/

@[specialize] private unsafe def probeStatsImpl (m : HashMap α β) : Nat × Float × Nat :=
  let cap := m.ctrl.size
  if m.slots.isEmpty || m.size == 0 then
    (cap, 0.0, 0)
  else
    let rec go (i total maxd : Nat) : Nat × Float × Nat :=
      if i < cap then
        if m.ctrl.uget i.toUSize lcProof != 0 then
          let x : α := unsafeCast (m.slots.uget (i.toUSize <<< 1) lcProof)
          let home := (scramble (hash x)).toNat % cap
          let d := (i + cap - home) % cap
          go (i + 1) (total + d) (max maxd d)
        else
          go (i + 1) total maxd
      else
        (cap, total.toFloat / m.size.toFloat, maxd)
    go 0 0 0

/-- `(capacity, average probe distance, max probe distance)` — see
    `Bench.HashSet.probeStats`. Not performance-sensitive (but still
    `unsafe` underneath: safe code cannot decode the untyped slots). -/
def probeStats (m : HashMap α β) : Nat × Float × Nat :=
  unsafe probeStatsImpl m

end HashMap

end Blaster.Data.HashMap
