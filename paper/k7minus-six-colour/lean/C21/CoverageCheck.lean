import C21.CoverageData
import C21.Model

namespace C21.CoverageCheck

set_option maxRecDepth 8192

open CoverageData

def edgeMask (datum : Nat) := datum % 2097152

private def digit (c : Char) : Nat :=
  let i := c.toNat
  if i = 45 then 62 else if i ≤ 57 then i-48 else if i ≤ 90 then i-55
  else if 97 ≤ i then i-61 else 63

private def within (needed known : Nat) : Bool := (needed &&& known) == needed

/-- The result includes the unused suffix so that both child certificates can be read in preorder. -/
private def walk (badTable goodTable : Array Nat) : Nat → List Char → Nat → Nat → Bool × List Char
  | n+1, a::b::tail, pos, neg =>
    let t := digit a * 64 + digit b
    if t < 21 then
      let left := walk badTable goodTable n tail (pos ||| 2^t) neg
      let right := walk badTable goodTable n left.2 pos (neg ||| 2^t)
      (left.1 && right.1, right.2)
    else if t < 161 then
      if h : t-21 < badTable.size then (within (edgeMask badTable[t-21]) pos, tail) else (false, tail)
    else
      if h : t-161 < goodTable.size then (within (edgeMask goodTable[t-161]) neg, tail) else (false, tail)
  | _, _, _, _ => (false, [])

private def top (badTable goodTable : Array Nat) (treeTable : Array String) : Nat → Nat → Nat → Bool
  | 0, pos, neg => (walk badTable goodTable 22 (treeTable[pos]?.getD "").toList pos neg).1
  | n+1, pos, neg => top badTable goodTable treeTable n (pos ||| 2^n) neg && top badTable goodTable treeTable n pos (neg ||| 2^n)

def Agrees (assignment : Nat → Bool) (mask : Nat) (value : Bool) : Prop :=
  ∀ i, mask.testBit i = true → assignment i = value

private theorem restrict {f : Nat → Bool} {small large : Nat} {v : Bool}
    (h : within small large = true) (hf : Agrees f large v) : Agrees f small v := by
  intro i hi
  have sub : small &&& large = small := by simpa [within] using h
  have eq := congrArg (fun m : Nat => m.testBit i) sub
  simp [hi] at eq
  exact hf _ eq

private theorem extend {f : Nat → Bool} {mask i : Nat} {v : Bool} (fmask : Agrees f mask v)
    (fi : f i = v) : Agrees f (mask ||| 2^i) v := by
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with h | rfl
  · exact fmask _ h
  · exact fi

private theorem walkSound {f : Nat → Bool} {Z : Prop} {badTable goodTable : Array Nat}
    (bad : ∀ i : Fin badTable.size, Agrees f (edgeMask badTable[i]) true → False)
    (good : ∀ i : Fin goodTable.size, Agrees f (edgeMask goodTable[i]) false → Z)
    (n : Nat) (s : List Char) (pos neg : Nat) (hp : Agrees f pos true) (hn : Agrees f neg false)
    (ok : (walk badTable goodTable n s pos neg).1 = true) : Z := by
  induction n generalizing s pos neg with
  | zero => change false = true at ok; contradiction
  | succ n ih =>
    cases s with
    | nil => change false = true at ok; contradiction
    | cons a tail =>
      cases tail with
      | nil => change false = true at ok; contradiction
      | cons b tail =>
        let t := digit a * 64 + digit b
        change (if t < 21 then
          let left := walk badTable goodTable n tail (pos ||| 2^t) neg
          let right := walk badTable goodTable n left.2 pos (neg ||| 2^t)
          (left.1 && right.1, right.2)
          else if t < 161 then
            if h : t-21 < badTable.size then (within (edgeMask badTable[t-21]) pos, tail) else (false,tail)
          else if h : t-161 < goodTable.size then (within (edgeMask goodTable[t-161]) neg, tail) else (false,tail)).1 = true at ok
        split at ok
        · simp only [Bool.and_eq_true] at ok
          cases he : f (digit a * 64 + digit b) with
          | true => exact ih _ _ _ (extend hp he) hn ok.1
          | false => exact ih _ _ _ hp (extend hn he) ok.2
        · split at ok
          · split at ok
            · exact False.elim (bad ⟨_,by assumption⟩ (restrict ok hp))
            · contradiction
          · split at ok
            · exact good ⟨_,by assumption⟩ (restrict ok hn)
            · contradiction

private theorem topSound {f : Nat → Bool} {Z : Prop} {badTable goodTable : Array Nat} (treeTable : Array String)
    (bad : ∀ i : Fin badTable.size, Agrees f (edgeMask badTable[i]) true → False)
    (good : ∀ i : Fin goodTable.size, Agrees f (edgeMask goodTable[i]) false → Z)
    (n pos neg : Nat) (hp : Agrees f pos true) (hn : Agrees f neg false)
    (ok : top badTable goodTable treeTable n pos neg = true) : Z := by
  induction n generalizing pos neg with
  | zero => exact walkSound bad good _ _ _ _ hp hn ok
  | succ n ih =>
    simp only [top, Bool.and_eq_true] at ok
    cases he : f n with
    | true => exact ih _ _ (extend hp he) hn ok.1
    | false => exact ih _ _ hp (extend hn he) ok.2

def TablesValid : Prop := top stars profiles trees 8 0 0 = true
instance : Decidable TablesValid := inferInstanceAs (Decidable (top stars profiles trees 8 0 0 = true))

/-- For every assignment avoiding the forbidden missing-edge triples, a certified
labelled profile has all of its required edges present. Only this theorem uses the tree. -/
theorem exhaustive (checked : TablesValid) (f : Nat → Bool)
    (legal : ∀ i : Fin stars.size, ¬ Agrees f (edgeMask stars[i]) true) :
    ∃ i : Fin profiles.size, Agrees f (edgeMask profiles[i]) false := by
  exact topSound trees legal (fun i h => ⟨i,h⟩) 8 0 0 (by simp [Agrees]) (by simp [Agrees]) checked

end C21.CoverageCheck
