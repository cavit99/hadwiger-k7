import PaperFour.TripleDominate

namespace PaperFour.TransferOrderedBlockOwnsReplacement
open C21 C21.Graph Finset
open scoped Classical
theorem transfer_ordered_block_owns_replacement : ∀ (G : Graph) (T B I J : Finset (Fin G.n)) (p q z t u v c h : Fin G.n) (a b : Fin G.n → Fin 6), let U : Finset (Fin G.n) := {u,v,c}; let V : Finset (Fin G.n) := {t,v,c}; let P : Finset (Fin G.n) := {p,q}; let proper := fun (f : Fin G.n → Fin 6) => ∀ x y : Fin G.n, x ∈ B ∪ T → y ∈ B ∪ T → G.graph.Adj x y → f x ≠ f y; let stable := fun (X : Finset (Fin G.n)) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → I.Nonempty → Disjoint I J → I ∪ J = U → proper a → proper b → b p = 1 → b q = 1 → b z = 2 → b t = 3 → (∀ w : Fin G.n, w ∈ I → a w = a z ∧ b w ≠ 2) → (∀ w : Fin G.n, w ∈ J → b w = 3) → h ∈ U → (∀ w : Fin G.n, w ∈ U → (G.graph.Adj z w ↔ w ≠ h)) → G.graph.Adj u t → (∀ X Y : Finset (Fin G.n), X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 3 → stable X → stable Y → ¬ Disjoint X Y) → h = u ∧ ∀ x y : Fin G.n, x ∈ T → y ∈ T → (b x = b y ↔ x = y ∨ (x ∈ V ∧ y ∈ V) ∨ (x ∈ P ∧ y ∈ P)) := by
  intro G T B I J p q z t u v c h a b
  dsimp only
  intro hnd hT _hInonempty _hIJdisj hIJ ha hb hbp hbq hbz hbt haI hbJ _hh hzAdj heut htriples
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true] at hnd
  rcases hnd with
    ⟨⟨hpq, hpz, hpt, hpu, hpv, hpc⟩, ⟨hqz, hqt, hqu, hqv, hqc⟩,
      ⟨hzt, hzu, hzv, hzc⟩, ⟨htu, htv, htc⟩, ⟨huv, huc⟩, hvc⟩
  have hUsub : ({u,v,c} : Finset (Fin G.n)) ⊆ T := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with hw | hw | hw <;> simp [hw, hT]
  have hBT : ∀ w ∈ T, w ∈ B ∪ T := fun _ hw => mem_union.mpr (Or.inr hw)
  have hzBT : z ∈ B ∪ T := hBT z (by simp [hT])
  have huBT : u ∈ B ∪ T := hBT u (by simp [hT])
  have htBT : t ∈ B ∪ T := hBT t (by simp [hT])
  have hIeq : ∀ w ∈ I, w = h := by
    intro w hw
    have hwU : w ∈ ({u,v,c} : Finset (Fin G.n)) := by
      rw [← hIJ]
      exact mem_union.mpr (Or.inl hw)
    by_contra hwh
    exact (ha z w hzBT (hBT w (hUsub hwU)) ((hzAdj w hwU).mpr hwh))
      (haI w hw).1.symm
  have hu3 : b u ≠ 3 := by
    intro hu
    exact hb u t huBT htBT heut (hu.trans hbt.symm)
  have huI : u ∈ I := by
    have huIJ : u ∈ I ∪ J := by rw [hIJ]; simp
    exact (mem_union.mp huIJ).resolve_right (fun huJ => hu3 (hbJ u huJ))
  have hhu : h = u := (hIeq u huI).symm
  have hu2 : b u ≠ 2 := (haI u huI).2
  have hbOther : ∀ w ∈ ({u,v,c} : Finset (Fin G.n)), w ≠ u → b w = 3 := by
    intro w hw hwu
    have hwIJ : w ∈ I ∪ J := by rw [hIJ]; exact hw
    exact hbJ w ((mem_union.mp hwIJ).resolve_left
      (fun hwI => hwu ((hIeq w hwI).trans hhu)))
  have hbv : b v = 3 := hbOther v (by simp) (Ne.symm huv)
  have hbc : b c = 3 := hbOther c (by simp) (Ne.symm huc)
  have hstable (X : Finset (Fin G.n)) (k : Fin 6) (hXT : X ⊆ T)
      (hX : ∀ w ∈ X, b w = k) : G.graph.IsIndepSet (↑X : Set (Fin G.n)) := by
    intro x hx y hy _ e
    change x ∈ X at hx
    change y ∈ X at hy
    exact hb x y (hBT x (hXT hx)) (hBT y (hXT hy)) e
      ((hX x hx).trans (hX y hy).symm)
  have hu1 : b u ≠ 1 := by
    intro hbu
    let X : Finset (Fin G.n) := {u,p,q}
    let Y : Finset (Fin G.n) := {t,v,c}
    have hXT : X ⊆ T := by
      intro w hw
      simp only [X, mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> simp [hw, hT]
    have hYT : Y ⊆ T := by
      intro w hw
      simp only [Y, mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> simp [hw, hT]
    have hXcard : X.card = 3 := by
      have hupq : u ∉ ({p,q} : Finset (Fin G.n)) := by
        simp [Ne.symm hpu, Ne.symm hqu]
      have hpq' : p ∉ ({q} : Finset (Fin G.n)) := by simp [hpq]
      change (insert u (insert p ({q} : Finset (Fin G.n)))).card = 3
      rw [Finset.card_insert_of_notMem hupq, Finset.card_insert_of_notMem hpq',
        Finset.card_singleton]
    have hYcard : Y.card = 3 := by
      have htvc : t ∉ ({v,c} : Finset (Fin G.n)) := by simp [htv, htc]
      have hvc' : v ∉ ({c} : Finset (Fin G.n)) := by simp [hvc]
      change (insert t (insert v ({c} : Finset (Fin G.n)))).card = 3
      rw [Finset.card_insert_of_notMem htvc, Finset.card_insert_of_notMem hvc',
        Finset.card_singleton]
    have hXs := hstable X 1 hXT (by
      intro w hw
      simp only [X, mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> simp [hw, hbu, hbp, hbq])
    have hYs := hstable Y 3 hYT (by
      intro w hw
      simp only [Y, mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> simp [hw, hbt, hbv, hbc])
    apply htriples X Y hXT hYT hXcard hYcard hXs hYs
    apply Finset.disjoint_left.mpr
    intro w hwX hwY
    simp only [X, mem_insert, mem_singleton] at hwX
    rcases hwX with hw | hw | hw
    · simp [Y, hw, Ne.symm htu, huv, huc] at hwY
    · simp [Y, hw, hpt, hpv, hpc] at hwY
    · simp [Y, hw, hqt, hqv, hqc] at hwY
  have h12 : (1 : Fin 6) ≠ 2 := by decide
  have h13 : (1 : Fin 6) ≠ 3 := by decide
  have h23 : (2 : Fin 6) ≠ 3 := by decide
  refine ⟨hhu, ?_⟩
  intro x y hx hy
  simp only [hT, mem_insert, mem_singleton] at hx hy
  rcases hx with ex | ex | ex | ex | ex | ex | ex <;>
    rcases hy with ey | ey | ey | ey | ey | ey | ey <;>
    rw [ex, ey] <;>
    simp [hbp, hbq, hbz, hbt, hbv, hbc,
      hu1, hu2, hu3, Ne.symm hu1, Ne.symm hu2, Ne.symm hu3,
      h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23,
      hpq, hpz, hpt, hpu, hpv, hpc, hqz, hqt, hqu, hqv, hqc,
      hzt, hzu, hzv, hzc, htu, htv, htc, huv, huc, hvc,
      Ne.symm hpq, Ne.symm hpz, Ne.symm hpt, Ne.symm hpu, Ne.symm hpv, Ne.symm hpc,
      Ne.symm hqz, Ne.symm hqt, Ne.symm hqu, Ne.symm hqv, Ne.symm hqc,
      Ne.symm hzt, Ne.symm hzu, Ne.symm hzv, Ne.symm hzc,
      Ne.symm htu, Ne.symm htv, Ne.symm htc, Ne.symm huv, Ne.symm huc, Ne.symm hvc]

end PaperFour.TransferOrderedBlockOwnsReplacement

#print axioms PaperFour.TransferOrderedBlockOwnsReplacement.transfer_ordered_block_owns_replacement
