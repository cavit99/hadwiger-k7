import SevenColour.EightPlan

namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

abbrev Index := Fin 16

def plan (i : Index) : Plan :=
  match i.val with
  | 0 => ⟨⟨[0,3,4,5,6],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4)]⟩, ⟨[1,2,4,5,6],[(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 1 => ⟨⟨[0,3,4,5,7],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4)]⟩, ⟨[1,2,4,5,7],[(0,1),(0,2),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 2 => ⟨⟨[0,3,5,6,7],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)]⟩, ⟨[1,2,5,6,7],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]⟩, 8⟩
  | 3 => ⟨⟨[0,3,4,6,7],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)]⟩, ⟨[1,2,4,6,7],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(3,4)]⟩, 8⟩
  | 4 => ⟨⟨[1,2,4,5,6],[(0,1),(0,2),(0,4),(1,2),(1,3),(1,4)]⟩, ⟨[0,3,4,5,6],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 5 => ⟨⟨[1,2,4,5,7],[(0,1),(0,2),(0,4),(1,2),(1,3),(1,4)]⟩, ⟨[0,3,4,5,7],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 6 => ⟨⟨[1,2,5,6,7],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)]⟩, ⟨[0,3,5,6,7],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(3,4)]⟩, 8⟩
  | 7 => ⟨⟨[1,2,4,6,7],[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)]⟩, ⟨[0,3,4,6,7],[(0,1),(0,3),(0,4),(1,2),(1,3),(1,4),(2,4),(3,4)]⟩, 8⟩
  | 8 => ⟨⟨[0,5,2,3,6],[(0,3),(0,1),(0,4),(2,1),(3,1),(1,4)]⟩, ⟨[1,4,2,3,6],[(0,2),(0,1),(0,4),(2,1),(3,1),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 9 => ⟨⟨[0,5,2,3,7],[(0,3),(0,1),(0,4),(2,1),(3,1),(1,4)]⟩, ⟨[1,4,2,3,7],[(0,2),(0,1),(0,4),(2,1),(3,1),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 10 => ⟨⟨[0,5,3,6,7],[(0,2),(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(2,3)]⟩, ⟨[1,4,3,6,7],[(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(2,4),(3,4)]⟩, 8⟩
  | 11 => ⟨⟨[0,5,2,6,7],[(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(2,3),(2,4)]⟩, ⟨[1,4,2,6,7],[(0,2),(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(3,4)]⟩, 8⟩
  | 12 => ⟨⟨[1,4,2,3,6],[(0,2),(0,1),(0,4),(2,1),(3,1),(1,4)]⟩, ⟨[0,5,2,3,6],[(0,3),(0,1),(0,4),(2,1),(3,1),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 13 => ⟨⟨[1,4,2,3,7],[(0,2),(0,1),(0,4),(2,1),(3,1),(1,4)]⟩, ⟨[0,5,2,3,7],[(0,3),(0,1),(0,4),(2,1),(3,1),(1,4),(2,4),(3,4)]⟩, 6⟩
  | 14 => ⟨⟨[1,4,3,6,7],[(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(2,3),(2,4)]⟩, ⟨[0,5,3,6,7],[(0,2),(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(3,4)]⟩, 8⟩
  | _ => ⟨⟨[1,4,2,6,7],[(0,2),(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(2,3)]⟩, ⟨[0,5,2,6,7],[(0,1),(0,3),(0,4),(2,1),(1,3),(1,4),(2,4),(3,4)]⟩, 8⟩

abbrev ls (p : Index) := (plan p).left.roots
abbrev rs (p : Index) := (plan p).right.roots

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem plans_valid : ∀ p, (plan p).Valid := by decide +kernel

def bad (j : Slot) : Slot := if j = 6 then 7 else if j = 7 then 6 else j

theorem compatible : ∀ i j : Slot, i ≠ bad j → ∃ p, i ∉ ls p ∧ j ∉ rs p := by
  decide +kernel

theorem balanced : ∀ i j : Slot, i ≠ j → ∃ p q,
    (i ∉ rs p ∨ j ∉ rs p) ∧ (i ∉ rs q ∨ j ∉ rs q) ∧ ls p ∪ ls q = univ := by
  decide +kernel

variable {G : Graph} {D A B : Finset (Fin G.n)} (L : Layout G D)

def Offers (A : Finset (Fin G.n)) (i : Slot) : Prop :=
  ∀ S : Finset Slot, i ∉ S → Supplies G A (S.image L.t) 8

theorem offer_of (i : Slot) (h : ∀ R ⊆ D.erase (L.t i), Supplies G A R 8) :
    Offers L A i := by
  intro S out
  apply h
  intro v m
  obtain ⟨j,mj,rfl⟩ := mem_image.mp m
  exact mem_erase.mpr ⟨fun e => out (L.t.injective e ▸ mj), L.mem j⟩

theorem both (sa : Shore G D A) (sb : Shore G D B) (dis : Disjoint A B)
    {i j : Slot} (a : Offers L A i) (b : Offers L B j) (ok : i ≠ bad j) :
    IsMinor K7 G.graph := by
  obtain ⟨p,left,right⟩ := compatible i j ok
  have cap := (plans_valid p).2.2.2.2.1
  have le : (plan p).cost ≤ 8 := by omega
  exact combine L _ (plans_valid p) sa sb dis
    (fun r e T h => a _ left r e T (h.trans le)) (b _ right)

def score (n : ℕ) (f : Slot → ℤ) (S : Finset Slot) :=
  (n : ℤ) - 1 + 2 * (∑ i ∈ S, f i) - ∑ i, f i

noncomputable def incident (A : Finset (Fin G.n)) (i : Slot) := weight G A (L.t i)

theorem dense (dv : RootedTargets) (facts : InitialBounds G) (sa : Shore G D A)
    (ea : Expands G A) {S : Finset Slot} {k : ℕ} (cap : k = 6 ∨ k = 8)
    (h : (k : ℤ) + 1 ≤ score A.card (incident L A) S) :
    Supplies G A (S.image L.t) k := by
  apply supply_dense dv facts sa ea (L.sub S) cap
  simp only [← L.all, sum_image L.t.injective.injOn]
  exact h

theorem mixed (dv : RootedTargets) (facts : InitialBounds G)
    (sa : Shore G D A) (sb : Shore G D B) (dis : Disjoint A B)
    (ea : Expands G A) (big : 10 ≤ A.card)
    {i j : Slot} (bi : Offers L B i) (bj : Offers L B j) (ne : i ≠ j) :
    IsMinor K7 G.graph := by
  obtain ⟨p,q,hp,hq,cov⟩ := balanced i j ne
  let f := incident L A
  have pos (x) (_ : x ∈ ls p ∩ ls q) : 0 ≤ f x :=
    le_trans (by decide : (0 : ℤ) ≤ 1)
      (weight_pos sa (card_pos.mp (by omega)) ea (L.mem x))
  have total := sum_union_inter (s₁ := ls p) (s₂ := ls q) (f := f)
  rw [cov] at total
  have nn := sum_nonneg pos
  have win (r : Index) (hr : i ∉ rs r ∨ j ∉ rs r) (high : 9 ≤ score A.card f (ls r)) :
      IsMinor K7 G.graph := by
    have cap := (plans_valid r).2.2.2.2.1
    apply combine L _ (plans_valid r) sa sb dis
    · apply dense L dv facts sa ea cap
      change (_ : ℤ) + 1 ≤ score A.card f (ls r)
      omega
    exact hr.elim (bi _) (bj _)
  apply (show 9 ≤ score A.card f (ls p) ∨ 9 ≤ score A.card f (ls q) by
    unfold score
    omega).elim (win p hp) (win q hq)

#print axioms mixed
end SevenColour.Eight
