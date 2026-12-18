import PaperFour.Bundle

namespace PaperFour.Singleton
open C21 C21.Graph Finset
open scoped Classical
theorem within_off_cut_iff (G : Graph) (T : Finset (Fin G.n)) (v x : Fin G.n)
    (hn : G.neighbours v = T) :
    Within G.graph (fun w => w ∉ T) v x ↔ x = v := by
  constructor
  · intro p
    have H : ∀ a y, Within G.graph (fun w => w ∉ T) a y → a = v → y = v := by
      intro a y q
      induction q with
      | refl =>
        intro ha
        exact ha
      | step _ hadj hc ih =>
        intro ha
        rw [ih ha] at hadj
        exact absurd (by rw [← hn]; simpa [Graph.neighbours] using hadj) hc
    exact H v x p rfl
  · rintro rfl
    exact Within.refl (by
      intro h
      rw [← hn] at h
      simp [Graph.neighbours] at h)
theorem singleton_no_triple : ∀ (G : Graph) (T U : Finset (Fin G.n)) (v : Fin G.n), G.Critical →
    KConnected 7 G → T.card = 7 → PaperFour.Cut G T → G.neighbours v = T →
    U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → False := by
  intro G T U v hC hK hT hCut hn hU hUcard hInd
  have hmem_nbr : ∀ x, x ∈ G.neighbours v ↔ G.graph.Adj v x := by
    intro x
    constructor
    · intro hx
      simpa [neighbours, Finset.mem_filter, Finset.mem_univ, SimpleGraph.mem_neighborFinset] using hx
    · intro hx
      simpa [neighbours, Finset.mem_filter, Finset.mem_univ, SimpleGraph.mem_neighborFinset] using hx
  have hUne : U.Nonempty := (Finset.card_pos).mp (by rw [hUcard]; decide)
  have hvT : v ∉ T := by
    intro hv
    exact G.graph.ne_of_adj ((hmem_nbr v).1 (by rwa [hn])) rfl
  obtain ⟨f, i, hfsep, hfi⟩ :=
    PaperFour.Bundle.component_exact G T U hC hK hT hCut hU hUne hInd v hvT
  have h4 : (T \ U).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_comm U T, Finset.inter_eq_right.mpr hU, hT, hUcard]
  set S : Finset (Fin 6) := insert i ((T \ U).image f) with hS
  have hle : S.card ≤ 5 := by
    have hstep : S.card ≤ (T \ U).card + 1 := by
      rw [hS]
      exact (Finset.card_insert_le i ((T \ U).image f)).trans
        (Nat.add_le_add_right Finset.card_image_le 1)
    rw [h4] at hstep
    exact hstep
  have hlt : S.card < Fintype.card (Fin 6) := by
    have hlt6 : S.card < 6 := lt_of_le_of_lt hle (by decide : 5 < 6)
    simpa [Fintype.card_fin] using hlt6
  have hex : ∃ c : Fin 6, c ∉ S := by
    by_contra h
    have hall : ∀ x : Fin 6, x ∈ S := by
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    have hS_eq : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard : S.card = Fintype.card (Fin 6) := by
      rw [hS_eq, Finset.card_univ]
    exact lt_irrefl _ (hcard ▸ hlt)
  obtain ⟨c, hc⟩ := hex
  have hcolorT : ∀ t ∈ T, f t ∈ S := by
    intro t ht
    rw [hS]
    by_cases htU : t ∈ U
    · rw [(hfi t ht).mpr htU]
      exact Finset.mem_insert_self i ((T \ U).image f)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr ⟨ht, htU⟩))
  have hcol : G.graph.Colorable 6 := by
    refine ⟨⟨fun x => if x = v then c else f x, ?_⟩⟩
    intro x y hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact absurd (hxv.trans hyv.symm) (G.graph.ne_of_adj hxy)
    · have hxcol : (if x = v then c else f x) = c := if_pos hxv
      have hycol : (if y = v then c else f y) = f y := if_neg hyv
      rw [hxcol, hycol]
      intro heq
      have hyT : y ∈ T := by
        rw [← hn]
        exact (hmem_nbr y).2 (hxv ▸ hxy)
      exact hc (heq.symm ▸ hcolorT y hyT)
    · have hxcol : (if x = v then c else f x) = f x := if_neg hxv
      have hycol : (if y = v then c else f y) = c := if_pos hyv
      rw [hxcol, hycol]
      intro heq
      have hxT : x ∈ T := by
        rw [← hn]
        exact (hmem_nbr x).2 (hyv ▸ hxy.symm)
      exact hc (heq ▸ hcolorT x hxT)
    · have hxcol : (if x = v then c else f x) = f x := if_neg hxv
      have hycol : (if y = v then c else f y) = f y := if_neg hyv
      rw [hxcol, hycol]
      intro heq
      have hxW : ¬ Within G.graph (fun w => w ∉ T) v x := by
        intro hw
        exact hxv ((within_off_cut_iff G T v x hn).1 hw)
      have hyW : ¬ Within G.graph (fun w => w ∉ T) v y := by
        intro hw
        exact hyv ((within_off_cut_iff G T v y hn).1 hw)
      exact hfsep x hxW y hyW hxy heq
  exact hC.1 hcol

end PaperFour.Singleton

#print axioms PaperFour.Singleton.singleton_no_triple
