
namespace Blaster.Data.HashSet

structure HashSet (α : Type u) [BEq α] [Hashable α] where
  /-- Per-slot control byte: `0` = empty, otherwise `0x80 ||| top 7 bits
      of the scrambled hash of the element stored in `data` at the same
      index. `ctrl.size` is always a power of two ≥ 8. -/
  ctrl : ByteArray
  /-- Slot contents. Either empty (before the first `insert`) or of size
      `ctrl.size`, with unoccupied slots holding an arbitrary placeholder
      (the first element ever inserted). -/
  data : Array α
  /-- Number of elements stored. -/
  size : Nat

variable {α : Type u} [BEq α] [Hashable α]

/-- Fold the high 32 bits of the hash into the low bits: slot indexing
    masks with `n - 1` and would otherwise ignore the high bits, where
    pointer-derived hashes carry most of their entropy. -/
@[inline] private def scramble (h : UInt64) : UInt64 :=
  h ^^^ (h >>> 32)

/-- Control byte for an occupied slot: tag bit + top 7 bits of the
    (scrambled) hash. Always non-zero, and independent of the low bits
    used for the slot index. -/
@[inline] private def fragOf (h : UInt64) : UInt8 :=
  (h >>> 57).toUInt8 ||| 0x80

/-- An all-zero (all-empty) control array of `n` bytes (`n` a power of two
    ≥ 1). Doubling `append`s are `memcpy`s, so this is O(n) at memcpy speed
    instead of a per-byte push loop. -/
private partial def zeroBytes (n : Nat) : ByteArray :=
  let rec go (b : ByteArray) : ByteArray :=
    if b.size < n then go (b ++ b) else b
  go (ByteArray.empty.push 0)

/-- Create an empty set. The real capacity is the next power of two `≥ max capacity 8`. -/
def emptyWithCapacity (capacity : Nat := 8) : HashSet α :=
  ⟨zeroBytes (Nat.nextPowerOfTwo (max capacity 8)), #[], 0⟩

instance : EmptyCollection (HashSet α) := ⟨emptyWithCapacity⟩
instance : Inhabited (HashSet α) := ⟨∅⟩

/-! ## `contains` -/

@[specialize] private unsafe def containsImpl (s : HashSet α) (a : α) : Bool :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := s.ctrl.usize - 1
  let rec go (i : USize) : Bool :=
    let c := s.ctrl.uget i lcProof
    if c == 0 then false
    else if c == frag then
      -- reference-equality fast path: skips the `BEq` call (and its
      -- refcount traffic on the stored element) for physical matches
      let x := s.data.uget i lcProof
      if ptrEq x a || x == a then true
      else go ((i + 1) &&& mask)
    else go ((i + 1) &&& mask)
  go (h.toUSize &&& mask)

/-- `O(1)` expected; reads the element only on a 7-bit hash-fragment match. -/
def HashSet.contains (s : HashSet α) (a : α) : Bool :=
  unsafe containsImpl s a

@[specialize] private unsafe def getImpl (s : HashSet α) (a : α) : Option α :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := s.ctrl.usize - 1
  let rec go (i : USize) : Option α :=
    let c := s.ctrl.uget i lcProof
    if c == 0 then none
    else if c == frag then
      -- reference-equality fast path: skips the `BEq` call (and its
      -- refcount traffic on the stored element) for physical matches
      let x := s.data.uget i lcProof
      if ptrEq x a || x == a then some x
      else go ((i + 1) &&& mask)
    else go ((i + 1) &&& mask)
  go (h.toUSize &&& mask)

/-- `O(1)` expected; reads the element only on a 7-bit hash-fragment match. -/
def HashSet.get? (s : HashSet α) (a : α) : Option α :=
  unsafe getImpl s a

/-! ## `insert` -/

/-- Rehash into a table of **4×** the capacity. Aggressive growth (the
    CPython-dict strategy — its tables resize to ~3× the live entry
    count) quarters the number of rehash passes versus doubling: total
    moves drop from ~2n to ~1.33n, and the transient old+new peak during
    the last grow is *smaller* because the second-to-last table is 4×
    smaller. `filler` (any element)
    initializes the unoccupied slots of the new `data` array. Stored
    control bytes are reused — they are a pure function of the hash. -/
@[specialize] private unsafe def growImpl
    (ctrl : ByteArray) (data : Array α) (size : Nat) (filler : α) : HashSet α :=
  let newCap := ctrl.size * 4
  let mask := newCap.toUSize - 1
  let rec findEmpty (nctrl : ByteArray) (j : USize) : USize :=
    if nctrl.uget j lcProof == 0 then j else findEmpty nctrl ((j + 1) &&& mask)
  let rec copy (i : Nat) (nctrl : ByteArray) (ndata : Array α) : HashSet α :=
    if i < ctrl.size then
      let c := ctrl.uget i.toUSize lcProof
      if c == 0 then
        copy (i + 1) nctrl ndata
      else
        let x := data.uget i.toUSize lcProof
        let j := findEmpty nctrl ((scramble (hash x)).toUSize &&& mask)
        copy (i + 1) (nctrl.uset j c lcProof) (ndata.uset j x lcProof)
    else
      ⟨nctrl, ndata, size⟩
  copy 0 (zeroBytes newCap) (Array.replicate newCap filler)

@[specialize] private unsafe def insertImpl (s : HashSet α) (a : α) : HashSet α :=
  let h := scramble (hash a)
  let frag := fragOf h
  let mask := s.ctrl.usize - 1
  -- new size and capacity as USize: keeps the per-insert load-factor
  -- check in machine arithmetic (no boxed `Nat` multiplications)
  let szu := s.size.toUSize + 1
  -- first insert: materialize the slot array, with `a` as the filler
  let s := if s.data.isEmpty then ⟨s.ctrl, Array.replicate s.ctrl.size a, s.size⟩ else s
  -- `go` destructures and reconstructs the set in the same function so
  -- the compiler's reset/reuse optimization recycles the record box
  -- instead of allocating a fresh one per insert
  let rec go (s : HashSet α) (i : USize) : HashSet α :=
    let ⟨ctrl, data, size⟩ := s
    let c := ctrl.uget i lcProof
    if c == 0 then
      let ctrl := ctrl.uset i frag lcProof
      let data := data.uset i a lcProof
      -- grow when load factor > 3/4 (same policy as `Std.HashSet`)
      if szu * 4 > (mask + 1) * 3 then
        growImpl ctrl data (size + 1) a
      else
        ⟨ctrl, data, size + 1⟩
    else if c == frag then
      let x := data.uget i lcProof
      if ptrEq x a || x == a then
        ⟨ctrl, data, size⟩
      else
        go ⟨ctrl, data, size⟩ ((i + 1) &&& mask)
    else
      go ⟨ctrl, data, size⟩ ((i + 1) &&& mask)
  go s (h.toUSize &&& mask)

/-- Insert `a`; if an equal element is already present the set is unchanged.
    `O(1)` amortized expected. In-place when the set is used linearly. -/
def HashSet.insert (s : HashSet α) (a : α) : HashSet α :=
  unsafe insertImpl s a

/-! ## Diagnostics -/

/-- `(capacity, average probe distance, max probe distance)` — the
    open-addressing analogue of chain statistics, for checking that the
    `Hashable` instance distributes well. Not performance-sensitive. -/
def probeStats (s : HashSet α) : Nat × Float × Nat := Id.run do
  let cap := s.data.size
  if cap == 0 || s.size == 0 then
    return (s.ctrl.size, 0.0, 0)
  let mut total := 0
  let mut maxd := 0
  for i in [0:cap] do
    if s.ctrl.get! i != 0 then
      if let some x := s.data[i]? then
        let home := (scramble (hash x)).toNat % cap
        let d := (i + cap - home) % cap
        total := total + d
        maxd := max maxd d
  return (cap, total.toFloat / s.size.toFloat, maxd)

end Blaster.Data.HashSet
