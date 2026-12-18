import PaperFour.Cuts
import PaperFour.CutEquiv
import PaperFour.SmallCutOrder
import PaperFour.JoinSeven

namespace PaperFour.FourComponentTriangleMinor
open C21 C21.Graph Finset
open scoped Classical
theorem four_component_triangle_minor : ∀ (G : Graph) (T K : Finset (Fin G.n)) (r : Fin 4 → Fin G.n), KConnected 7 G → T.card = 7 → (∀ i, r i ∉ T) → (∀ i j, i ≠ j → ¬ Within G.graph (fun z => z ∉ T) (r i) (r j)) → K ⊆ T → K.card = 3 → (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.graph.Adj x y) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G T K r hc hT hr hdiff hKT hK hclique
  have hmem (A : Finset (Fin G.n)) (v : Fin G.n) :
      v ∈ G.boundary A ↔ v ∉ A ∧ ∃ x ∈ A, G.graph.Adj x v := by
    unfold C21.Graph.boundary
    first
    | exact mem_vertexBoundary A v
    | exact mem_vertexBoundary G.graph A v
    | simpa only [vertexBoundary, Finset.mem_filter, Finset.mem_univ, true_and]
    | simp [vertexBoundary, and_comm] <;> aesop (add safe [SimpleGraph.Adj.symm])
  have hcut : Cut G T :=
    (PaperFour.CutEquiv.cut_equiv G T).2
      ⟨r 0, hr 0, r 1, hr 1, hdiff 0 1 (by decide)⟩
  have hmin : ∀ S ⊂ T, ¬ Cut G S := by
    intro S hST hS
    obtain ⟨A, hA, _, hAS, b, hbA, hbS⟩ := hS
    have hsep : G.Separated A ({b} : Finset (Fin G.n)) := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro x hx hx'
        have e : x = b := Finset.mem_singleton.mp hx'
        exact hbA (e ▸ hx)
      · intro x hx y hy e
        have hyb : y = b := Finset.mem_singleton.mp hy
        rw [hyb] at e
        exact hbS (hAS ((hmem A b).mpr ⟨hbA, x, hx, e⟩))
    have h₁ := hc.2 A {b} hA (by simp) hsep
    have h₂ := Finset.card_le_card hAS
    have h₃ := Finset.card_lt_card hST
    omega
  have hfull (i : Fin 4) := PaperFour.Cuts.full_boundary G T hcut hmin (r i) (hr i)
  choose A hA hboundary using hfull
  have hout (i : Fin 4) (x : Fin G.n) (hx : x ∈ A i) : x ∉ T :=
    ((hA i x).mp hx).finish
  have hapart (i j : Fin 4) (hij : i ≠ j) (x : Fin G.n)
      (hx : x ∈ A i) (hy : x ∈ A j) : False :=
    hdiff i j hij (((hA i x).mp hx).trans (((hA j x).mp hy).reverse))
  have hsee (i : Fin 4) (v : Fin G.n) (hv : v ∈ T) :
      ∃ x ∈ A i, G.graph.Adj x v := by
    have hv' : v ∈ G.boundary (A i) := by simpa only [hboundary i] using hv
    exact ((hmem (A i) v).mp hv').2
  have hcard : (T \ K).card = 4 := by
    rw [Finset.card_sdiff_of_subset hKT, hT, hK]
  have hct : Fintype.card ↥(T \ K) = 4 := by
    simpa only [Fintype.card_coe] using hcard
  have hcs : Fintype.card ↥K = 3 := by
    simpa only [Fintype.card_coe] using hK
  let et : Fin 4 ≃ ↥(T \ K) := (Fintype.equivFinOfCardEq hct).symm
  let es : Fin 3 ≃ ↥K := (Fintype.equivFinOfCardEq hcs).symm
  let t (i : Fin 4) : Fin G.n := (et i).val
  let s (k : Fin 3) : Fin G.n := (es k).val
  have ht (i : Fin 4) : t i ∈ T ∧ t i ∉ K := Finset.mem_sdiff.mp (et i).property
  have hs (k : Fin 3) : s k ∈ K := (es k).property
  have hti : Function.Injective t := fun _ _ e => et.injective (Subtype.ext e)
  have hsi : Function.Injective s := fun _ _ e => es.injective (Subtype.ext e)
  let B : Fin 4 ⊕ Fin 3 → Finset (Fin G.n) :=
    Sum.elim (fun i => insert (t i) (A i)) (fun k => {s k})
  have hnon (p : Fin 4 ⊕ Fin 3) : (B p).Nonempty := by
    cases p with
    | inl i => exact ⟨t i, by simp [B]⟩
    | inr k => exact ⟨s k, by simp [B]⟩
  have hdisj : Pairwise (fun p q => Disjoint (B p) (B q)) := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    cases p with
    | inl i =>
      change x ∈ insert (t i) (A i) at hx
      cases q with
      | inl j =>
        change x ∈ insert (t j) (A j) at hy
        have hij : i ≠ j := fun e => hpq (congrArg Sum.inl e)
        rcases Finset.mem_insert.mp hx with e | hx
        · rcases Finset.mem_insert.mp hy with f | hy
          · exact hij (hti (e.symm.trans f))
          · exact hout j x hy (e.symm ▸ (ht i).1)
        · rcases Finset.mem_insert.mp hy with f | hy
          · exact hout i x hx (f.symm ▸ (ht j).1)
          · exact hapart i j hij x hx hy
      | inr k =>
        change x ∈ ({s k} : Finset (Fin G.n)) at hy
        have f := Finset.mem_singleton.mp hy
        rcases Finset.mem_insert.mp hx with e | hx
        · exact (ht i).2 (e ▸ (f.symm ▸ hs k))
        · exact hout i x hx (f.symm ▸ hKT (hs k))
    | inr k =>
      change x ∈ ({s k} : Finset (Fin G.n)) at hx
      have e := Finset.mem_singleton.mp hx
      cases q with
      | inl i =>
        change x ∈ insert (t i) (A i) at hy
        rcases Finset.mem_insert.mp hy with f | hy
        · exact (ht i).2 (f ▸ (e.symm ▸ hs k))
        · exact hout i x hy (e.symm ▸ hKT (hs k))
      | inr l =>
        change x ∈ ({s l} : Finset (Fin G.n)) at hy
        exact hpq (congrArg Sum.inr (hsi (e.symm.trans (Finset.mem_singleton.mp hy))))
  have hconn (p : Fin 4 ⊕ Fin 3) (x y : Fin G.n) (hx : x ∈ B p) (hy : y ∈ B p) :
      Within G.graph (fun z => z ∈ B p) x y := by
    cases p with
    | inl i =>
      have base (z : Fin G.n) (hz : z ∈ A i) :
          Within G.graph (fun w => w ∈ B (.inl i)) (r i) z := by
        apply Within.mono _ (((hA i z).mp hz).inComponent)
        intro w hw
        exact Finset.mem_insert_of_mem ((hA i w).mpr hw)
      have reach (z : Fin G.n) (hz : z ∈ B (.inl i)) :
          Within G.graph (fun w => w ∈ B (.inl i)) (r i) z := by
        change z ∈ insert (t i) (A i) at hz
        rcases Finset.mem_insert.mp hz with e | hz
        · obtain ⟨w, hw, he⟩ := hsee i (t i) (ht i).1
          rw [e]
          exact .step (base w hw) he (by simp [B])
        · exact base z hz
      exact (reach x hx).reverse.trans (reach y hy)
    | inr k =>
      change x ∈ ({s k} : Finset (Fin G.n)) at hx
      change y ∈ ({s k} : Finset (Fin G.n)) at hy
      rw [(Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm]
      exact .refl hy
  have hedge (p q : Fin 4 ⊕ Fin 3) (hpq : p ≠ q) :
      ∃ x ∈ B p, ∃ y ∈ B q, G.graph.Adj x y := by
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        obtain ⟨x, hx, ha⟩ := hsee i (t j) (ht j).1
        exact ⟨x, by simp [B, hx], t j, by simp [B], ha⟩
      | inr k =>
        obtain ⟨x, hx, ha⟩ := hsee i (s k) (hKT (hs k))
        exact ⟨x, by simp [B, hx], s k, by simp [B], ha⟩
    | inr k =>
      cases q with
      | inl i =>
        obtain ⟨y, hy, ha⟩ := hsee i (s k) (hKT (hs k))
        exact ⟨s k, by simp [B], y, by simp [B, hy], ha.symm⟩
      | inr l =>
        have hkl : s k ≠ s l := fun e => hpq (congrArg Sum.inr (hsi e))
        exact ⟨s k, by simp [B], s l, by simp [B], hclique _ (hs k) _ (hs l) hkl⟩
  let e : Fin 7 ≃ Fin 4 ⊕ Fin 3 :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 4 ⊕ Fin 3) = 7)).symm
  let S (i : Fin 7) : Set (Fin G.n) := ↑(B (e i))
  have hSn (i : Fin 7) : (S i).Nonempty := hnon (e i)
  have hSd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr
      (Finset.disjoint_left.mp (hdisj (fun h => hij (e.injective h))))
  have hSw (i : Fin 7) (x y : Fin G.n) (hx : x ∈ S i) (hy : y ∈ S i) :
      Within G.graph (S i) x y := hconn (e i) x y hx hy
  have hSe (i j : Fin 7) (hij : (⊤ : SimpleGraph (Fin 7)).Adj i j) :
      ∃ x y, S i x ∧ S j y ∧ G.graph.Adj x y := by
    obtain ⟨x, hx, y, hy, ha⟩ := hedge (e i) (e j) (fun h => hij.ne (e.injective h))
    exact ⟨x, y, hx, hy, ha⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact hSn
    | intros
      by_contra hij
      exact Set.disjoint_left.mp (hSd hij) (by assumption) (by assumption)
    | intros
      exact hSw _ _ _ (by assumption) (by assumption)
    | intro i j hij
      exact hSe i j hij

end PaperFour.FourComponentTriangleMinor

#print axioms PaperFour.FourComponentTriangleMinor.four_component_triangle_minor
