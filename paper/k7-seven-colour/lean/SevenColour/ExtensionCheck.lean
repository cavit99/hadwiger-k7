/-! Standalone Lean 4.19 kernel checker for the link census.
The data generator has no proof authority. Each entry just says which
test to repeat, or gives a child index and a four-bit relabelling as in
Paper 2. Unlike Paper 2 the parent and child masks store both directions.
No Mathlib or graph imports are needed to check the large tables. -/
namespace SevenColour.Census

def bit (g i j : Nat) : Bool := g.testBit (9*i+j)

def extension (n g m i j : Nat) : Bool :=
  if i == n then (j != n && m.testBit j)
  else if j == n then m.testBit i
  else bit g i j

def count (n : Nat) (p : Nat → Bool) := (List.range n).countP p

def perm (w i : Nat) := (w >>> (4*i)) % 16

def relabel (n g m child w : Nat) : Bool :=
  (List.range (n+1)).all fun i =>
    perm w i ≤ n && (List.range (n+1)).all fun j =>
      ((i == j) == (perm w i == perm w j)) &&
      (extension n g m i j == bit child (perm w i) (perm w j))

def monochrome (n g m a b c : Nat) : Bool :=
  let v := m.testBit a
  a < b && b < c && c < n &&
  (m.testBit b == v) && (m.testBit c == v) &&
  (bit g a b == v) && (bit g a c == v) && (bit g b c == v)

/-- Tags 0 through 3 witness a forbidden extension. Tag 4 and above
give the index of an isomorphic child and the permutation. -/
def check (n g : Nat) (next : Array Nat) (m proof : Nat) : Bool :=
  let p := proof / 8
  let e := extension n g m
  match proof % 8 with
  | 0 => decide (4 < count n m.testBit)
  | 1 => p < n && decide (count n m.testBit < count (n+1) (e p))
  | 2 =>
    let i := p / 16
    let j := p % 16
    i < j && j ≤ n && e i j && decide (6 < count (n+1) fun k => e i k || e j k)
  | 3 => monochrome n g m (p / 256) ((p / 16) % 16) (p % 16)
  | _ =>
    match next[p % 256]? with
    | none => false
    | some child => relabel n g m child (p / 256)

def checkRow (n g : Nat) (next : Array Nat) (row : List Nat) : Bool :=
  (row.length == 2^n) && (((List.range (2^n)).zip row).all fun p => check n g next p.1 p.2)

def CoveredStep (n g : Nat) (next : Array Nat) : Prop :=
  ∃ row : List Nat, checkRow n g next row = true

end SevenColour.Census
