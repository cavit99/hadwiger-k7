import PaperFour.DenseLiterature
import PaperFour.CriticalSixCliqueDiskConfigurationsFromOwnedExceptions
import PaperFour.PinnedCliqueFailuresProduceCommonCoreCone
import PaperFour.CliqueDiskEulerChargeFromCone
import PaperFour.CliqueDiskFiveRotationFromNonseparatingTriangles
import PaperFour.CriticalSixTriangleCommonBoundFromFmwWheel
import PaperFour.CliqueDiskRimDataYieldsOwnedExceptions
import PaperFour.CriticalSixFiveCliqueBudgetFromNiuZhangPlanarity
import PaperFour.ThreeRootPastingHostConnectivity
import PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin
import PaperFour.CriticalSixHfiveCloseFromAlignedPastedRim
import PaperFour.CriticalSixCertifiedFourRimOverlap
import PaperFour.FiveRimDeletePinWheelCertificate
import PaperFour.CertifiedWheelMinorFourColour
import PaperFour.HsixOppositePairsObstruction
import PaperFour.CriticalSixHsixTwoFiveWheelsClose
import PaperFour.HfourExchangeWalkAndOmissions
import PaperFour.ExchangeOwnershipFromExtendibleDoubleLinks
import PaperFour.FourRootModelFromNonedgePairingRequests
import PaperFour.HfourSingleAndFiveCycleDouble
import PaperFour.SwitchOne
import PaperFour.FiveCycleRootedModelCleanCrossing
import PaperFour.Glue

namespace PaperFour.DenseCloseCDH
open C21 C21.Graph Finset
open scoped Classical

private abbrev DenseCut := PaperFour.DenseLiterature.DenseCut
private abbrev Literature := PaperFour.DenseLiterature.Literature
private abbrev planar := PaperFour.DenseLiterature.planar
private abbrev cone {n : Nat} := @PaperFour.DenseLiterature.cone n
private abbrev addPin {n : Nat} := @PaperFour.DenseLiterature.addPin n

/-! ### Part 1: Shared Clique-Disk Machinery (CD1, CD2, CD3) -/

private theorem dense_triangle_common_bound {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G) :
    ∀ X : Finset (Fin G.n), X.card = 3 →
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3 := by
  intro X hX hXcl Y hY
  have hcard : Fintype.card ↥X = 3 := by simpa only [Fintype.card_coe] using hX
  let eX : Fin 3 ≃ ↥X := (Fintype.equivFinOfCardEq hcard).symm
  let t : Fin 3 → Fin G.n := fun i => (eX i).val
  have ht_adj : ∀ i j : Fin 3, i ≠ j → G.graph.Adj (t i) (t j) := by
    intro i j hij
    apply hXcl (t i) (eX i).property (t j) (eX j).property
    intro heq
    exact hij (eX.injective (Subtype.ext heq))
  refine PaperFour.CriticalSixTriangleCommonBoundFromFmwWheel.critical_six_triangle_common_bound_from_fmw_wheel
    G T t h.crit h.conn h.card h.cut ht_adj lit.fmw6 lit.route.four Y ?_
  intro y hy i
  exact (hY y hy (t i) (eX i).property).symm

private theorem dense_five_clique_budget {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G) :
    ((univ : Finset (Finset (Fin G.n))).filter
      (fun Q => Q.card = 5 ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.graph.Adj u v))).card ≤ 4 :=
  PaperFour.CriticalSixFiveCliqueBudgetFromNiuZhangPlanarity.critical_six_five_clique_budget_from_niu_zhang_planarity
    G T h.crit h.conn h.card h.cut (dense_triangle_common_bound h lit) lit.niuzhang lit.route.four

private theorem dense_clique_disk_owned_one_side {G : Graph} {T A B W : Finset (Fin G.n)}
    {a b c : Fin G.n}
    (h : DenseCut G T A B) (lit : Literature G)
    (hW : W.card = 4) (hcl : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.graph.Adj x y)
    (hnod : [a, b, c].Nodup) (hdW : Disjoint W ({a, b, c} : Finset (Fin G.n)))
    (hTW : T = W ∪ {a, b, c}) (hab : ¬ G.graph.Adj a b) :
    let linked := fun (d : Fin G.n) =>
      ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
        X ∩ T = {a, b} ∧ Y ∩ T = {c, d} ∧
        (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
        (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)
    let F := W.filter (fun d => ¬ linked d)
    F.card = 2 →
    ∃ J ⊆ A, 3 ≤ J.card ∧ ∀ z ∈ J, G.deg z = 7 ∧
      ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧
        (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.graph.Adj x y) ∧
        (∀ v ∈ K, v ∉ W → G.deg v = 7 → v = z) := by
  intro linked F hF2
  let r : Fin 3 → Fin G.n := ![a, b, c]
  have hab_ne : a ≠ b := by
    intro he; exact (List.nodup_cons.mp hnod).1 (by simp [he])
  have hac_ne : a ≠ c := by
    intro he; exact (List.nodup_cons.mp hnod).1 (by simp [he])
  have hbc_ne : b ≠ c := by
    intro he; exact (List.nodup_cons.mp (List.nodup_cons.mp hnod).2).1 (by simp [he])
  have hr_inj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [r, hab_ne, hac_ne, hbc_ne, hab_ne.symm, hac_ne.symm, hbc_ne.symm] at hij ⊢
  have hr_img : (univ : Finset (Fin 3)).image r = ({a, b, c} : Finset (Fin G.n)) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [r]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hWr : Disjoint W ((univ : Finset (Fin 3)).image r) := hr_img.symm ▸ hdW
  have hTr : T = W ∪ (univ : Finset (Fin 3)).image r := hr_img.symm ▸ hTW
  have hfail : ∀ x ∈ F, ¬ (∃ X Y : Finset (Fin G.n),
      X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧ X ∩ T = {r 0, r 1} ∧ Y ∩ T = {r 2, x} ∧
      (∀ Q ∈ ([X, Y] : List (Finset (Fin G.n))), ∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v)) := by
    intro x hx ⟨X, Y, hX, hY, hXY, hXT, hYT, hQ⟩
    exact (Finset.mem_filter.mp hx).2 ⟨X, Y, hX, hY, hXY, hXT, hYT, hQ X (by simp), hQ Y (by simp)⟩
  obtain ⟨E, L, a', b', c', hEA, _hEcard, hLE, hnod', hWdisjC', hEdisjC', hbdE_eq, hab', hEneighC',
      hLcov, _hUconn, hLcone⟩ :=
    PaperFour.PinnedCliqueFailuresProduceCommonCoreCone.pinned_clique_failures_produce_common_core_cone
      G A B T W F r h.crit h.conn h.cut h.sep h.nonemptyB (le_trans (by decide) h.cardA)
      h.bdA h.card hW hr_inj hWr hTr (Finset.filter_subset _ _) (le_of_eq hF2.symm)
      hcl hab hfail
      (by
        intro E s hEB hbd7 hs D hDsub hnot
        have hEdis : Disjoint E (G.boundary E) :=
          Finset.disjoint_left.mpr (fun x hx hbdx => (PaperFour.Bundle.boundary_mem_iff.mp hbdx).1 hx)
        exact PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
          G E B (G.boundary E) s h.conn hbd7 hs hDsub hEdis (Subset.refl _) hEB h.nonemptyB hnot lit.route.web)
      lit.whitney_faces
  have ⟨hk6, heuler⟩ :=
    PaperFour.CliqueDiskEulerChargeFromCone.clique_disk_euler_charge_from_cone
      G E L a' b' c' hnod' hEdisjC' hLE hEneighC' hLcone lit.route.euler
  have hEB_sep : G.Separated E B :=
    ⟨Finset.disjoint_of_subset_left hEA h.sep.1, fun e he b' hb' => h.sep.2 e (hEA he) b' hb'⟩
  have hrot :=
    PaperFour.CliqueDiskFiveRotationFromNonseparatingTriangles.clique_disk_five_rotation_from_nonseparating_triangles
      G E B W F L a' b' c' h.crit h.conn hEB_sep h.nonemptyB hnod' hEdisjC' hWdisjC' hbdE_eq
      hW (Finset.filter_subset _ _) hF2 hLE hab' hLcov hLcone lit.planar_deg5_rot
  let C' : Finset (Fin G.n) := {a', b', c'}
  have hEW : Disjoint E W := by
    refine Finset.disjoint_of_subset_left hEA ?_
    refine Finset.disjoint_of_subset_right ?_ h.disjointA
    rw [hTW]; exact Finset.subset_union_left
  have hbdE_comm : G.boundary E = C' ∪ W := hbdE_eq.trans (Finset.union_comm W C')
  have hIF : ∀ x ∈ E \ L, ∀ y ∈ F, ¬ G.graph.Adj x y := by
    intro x hx y hy hxy
    exact (Finset.mem_sdiff.mp hx).2 (hLcov x (Finset.mem_sdiff.mp hx).1 y hy hxy)
  obtain ⟨J, hJE, hJcard, hJprop⟩ :=
    PaperFour.CliqueDiskRimDataYieldsOwnedExceptions.clique_disk_rim_data_yields_owned_exceptions
      G E L C' W F h.crit h.conn hLE hEW hWdisjC'.symm hbdE_comm hW hcl
      (Finset.filter_subset _ _) hF2 hIF hk6 heuler hrot (dense_triangle_common_bound h lit)
  exact ⟨J, hJE.trans hEA, hJcard, hJprop⟩

private theorem close_clique_disk {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (h01 : ¬ G.graph.Adj (s 0) (s 1))
    (h6W : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 7)), ¬ G.graph.Adj (s 6) (s i))
    (hWcl : ∀ i ∈ ({2, 3, 4, 5} : Finset (Fin 7)), ∀ j ∈ ({2, 3, 4, 5} : Finset (Fin 7)),
      i ≠ j → G.graph.Adj (s i) (s j)) :
    False := by
  let Widx : Finset (Fin 7) := {2, 3, 4, 5}
  let W : Finset (Fin G.n) := Widx.image s
  let a := s 0
  let b := s 1
  let c := s 6
  have hWcard : W.card = 4 := by
    rw [Finset.card_image_of_injective _ hs]; decide
  have hWclique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.graph.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hWcl i hi j hj (fun hij => hxy (congrArg s hij))
  have hnod : [a, b, c].Nodup := by
    simp only [a, b, c, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, hs.eq_iff]
    decide
  have hdW : Disjoint W ({a, b, c} : Finset (Fin G.n)) := by
    rw [Finset.disjoint_left]
    intro x hxW hxabc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxW
    simp only [a, b, c, Finset.mem_insert, Finset.mem_singleton, hs.eq_iff] at hxabc
    have hnot : ¬ (i = 0 ∨ i = 1 ∨ i = 6) := by
      clear hxW hxabc; revert i hi; decide
    exact hnot hxabc
  have hTW : T = W ∪ {a, b, c} := by
    ext x
    rw [hrange x, Finset.mem_union]
    simp only [W, Widx, a, b, c, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨2, by decide, rfl⟩
      · exact Or.inl ⟨3, by decide, rfl⟩
      · exact Or.inl ⟨4, by decide, rfl⟩
      · exact Or.inl ⟨5, by decide, rfl⟩
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (⟨i, _, rfl⟩ | rfl | rfl | rfl)
      · exact ⟨i, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨6, rfl⟩
  have hcW : ∀ x ∈ W, ¬ G.graph.Adj c x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact h6W i hi
  let r : Fin 3 → Fin G.n := ![a, b, c]
  have hr_inj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r, a, b, c, hs.eq_iff] at hij ⊢
  have hr_img : (univ : Finset (Fin 3)).image r = ({a, b, c} : Finset (Fin G.n)) := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [r]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hWr : Disjoint W ((univ : Finset (Fin 3)).image r) := hr_img.symm ▸ hdW
  have hTr : T = W ∪ (univ : Finset (Fin 3)).image r := hr_img.symm ▸ hTW
  refine PaperFour.CriticalSixCliqueDiskConfigurationsFromOwnedExceptions.critical_six_clique_disk_configurations_from_owned_exceptions
    G T A B W a b c h.crit h.sep h.part h.ind hWcard hWclique hnod hdW hTW h01 hcW ?_ ?_
    (dense_five_clique_budget h lit)
  · intro U hU
    have capSide : ∀ (X Y : Finset (Fin G.n)), DenseCut G T X Y →
        (W.filter (fun d => ¬ ∃ P Q : Finset (Fin G.n), P ⊆ X ∪ T ∧ Q ⊆ X ∪ T ∧ Disjoint P Q ∧
          P ∩ T = {a, b} ∧ Q ∩ T = {c, d} ∧
          (∀ x ∈ P, ∀ y ∈ P, Within G.graph (fun z => z ∈ P) x y) ∧
          (∀ x ∈ Q, ∀ y ∈ Q, Within G.graph (fun z => z ∈ Q) x y))).card ≤ 2 := by
      intro X Y hXY
      refine PaperFour.DenseLiterature.dense_single_side_clique_disk_cap
        hXY lit r hWcard hr_inj hWr hTr (Finset.filter_subset _ _) hWclique ?_
      intro x hx ⟨P, Q, hP, hQ, hPQ, hPT, hQT, hconn⟩
      exact (Finset.mem_filter.mp hx).2 ⟨P, Q, hP, hQ, hPQ, hPT, hQT, hconn P (by simp), hconn Q (by simp)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hUA | hUB
    · rw [hUA]; exact capSide A B h
    · rw [hUB]; exact capSide B A h.swap
  · intro U hU hF2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hUA | hUB
    · rw [hUA]; exact dense_clique_disk_owned_one_side h lit hWcard hWclique hnod hdW hTW h01 (by rw [← hUA]; exact hF2)
    · rw [hUB]; exact dense_clique_disk_owned_one_side h.swap lit hWcard hWclique hnod hdW hTW h01 (by rw [← hUB]; exact hF2)

theorem close_cd1 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  refine close_clique_disk h lit s hs hrange ?_ ?_ ?_
  · exact (hM 0 1 (by decide)).mp (by decide)
  · intro i hi
    have hne : (6 : Fin 7) ≠ i := by revert i hi; decide
    exact (hM 6 i hne).mp (by revert i hi; decide)
  · intro i hi j hj hij
    by_contra hna
    have hmem := (hM i j hij).mpr hna
    clear hna; revert i hi j hj hij hmem; decide

theorem close_cd2 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  refine close_clique_disk h lit s hs hrange ?_ ?_ ?_
  · exact (hM 0 1 (by decide)).mp (by decide)
  · intro i hi
    have hne : (6 : Fin 7) ≠ i := by revert i hi; decide
    exact (hM 6 i hne).mp (by revert i hi; decide)
  · intro i hi j hj hij
    by_contra hna
    have hmem := (hM i j hij).mpr hna
    clear hna; revert i hi j hj hij hmem; decide

theorem close_cd3 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(2,6),(3,6),(4,6),(5,6),(0,2),(0,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  refine close_clique_disk h lit s hs hrange ?_ ?_ ?_
  · exact (hM 0 1 (by decide)).mp (by decide)
  · intro i hi
    have hne : (6 : Fin 7) ≠ i := by revert i hi; decide
    exact (hM 6 i hne).mp (by revert i hi; decide)
  · intro i hi j hj hij
    by_contra hna
    have hmem := (hM i j hij).mpr hna
    clear hna; revert i hi j hj hij hmem; decide

/-! ### Part 2: Two-Disk Pasting Helper (`lem:paste(a)`) -/

private theorem two_disk_pasting_to_five_wheel {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G) (a b c x y : Fin G.n)
    (hnod : [a, b, c, x, y].Nodup)
    (hT : ∀ z ∈ [a, b, c, x, y], z ∈ T)
    (hfail1 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {a, b} ∧ Y ∩ T = {c, x} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v))
    (hfail2 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {b, c} ∧ Y ∩ T = {a, y} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)) :
    let r : Fin 5 → Fin G.n := ![a, x, b, y, c]
    let S := (univ : Finset (Fin 5)).image r
    let U := A ∪ S
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n =>
      (u ∈ U ∧ v ∈ U ∧ G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) ∨
        ∃ i : Fin 5, u = r i ∧ v = r (i + 1))
    planar (Option (Fin G.n)) (cone H S) := by
  have hne : (a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ y) ∧
      (b ≠ c ∧ b ≠ x ∧ b ≠ y) ∧ (c ≠ x ∧ c ≠ y) ∧ x ≠ y := by
    simpa [List.nodup_cons, and_assoc, and_left_comm, and_comm] using hnod
  have haT : a ∈ T := hT a (by simp)
  have hbT : b ∈ T := hT b (by simp)
  have hcT : c ∈ T := hT c (by simp)
  have hxT : x ∈ T := hT x (by simp)
  have hyT : y ∈ T := hT y (by simp)
  have hAT : Disjoint A T := h.disjointA
  have hdisj5 : Disjoint A ({a, b, c, x, y} : Finset (Fin G.n)) := by
    refine Finset.disjoint_of_subset_right ?_ hAT
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  let C : Finset (Fin G.n) := {a, b, c}
  let V : Finset (Fin G.n) := A ∪ C
  have hCT : C ⊆ T := by
    intro z hz
    simp only [C, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hCcard : C.card = 3 := by
    simp [C, hne.1.1, hne.1.2.1, hne.2.1.1]
  let J : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n =>
    u ∈ V ∧ v ∈ V ∧ (((u ∈ A ∨ v ∈ A) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v)))
  have hJ_iff : ∀ u v : Fin G.n, J.Adj u v ↔ u ∈ V ∧ v ∈ V ∧
      (((u ∈ A ∨ v ∈ A) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v)) := by
    intro u v
    rw [PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin.retainedPin_fromRel_adj]
    constructor
    · rintro ⟨huv, ⟨hu, hv, hrel⟩ | ⟨hv, hu, hrel⟩⟩
      · exact ⟨hu, hv, hrel⟩
      · refine ⟨hu, hv, ?_⟩
        rcases hrel with ⟨hA, hadj⟩ | ⟨hvC, huC, _⟩
        · exact Or.inl ⟨hA.symm, hadj.symm⟩
        · exact Or.inr ⟨huC, hvC, huv⟩
    · rintro ⟨hu, hv, hrel⟩
      refine ⟨?_, Or.inl ⟨hu, hv, hrel⟩⟩
      rcases hrel with ⟨_, hadj⟩ | ⟨_, _, huv⟩
      · exact G.graph.ne_of_adj hadj
      · exact huv
  have hJ_pasting : ∀ u ∈ A ∪ C, ∀ v ∈ A ∪ C,
      J.Adj u v ↔ (G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v) := by
    intro u hu v hv
    rw [hJ_iff u v]
    simp only [V, hu, hv, true_and, and_comm]
  obtain ⟨hVcard, hVconn⟩ :=
    PaperFour.ThreeRootPastingHostConnectivity.three_root_pasting_host_connectivity
      G T A B C J h.conn h.card h.sep h.nonemptyA h.nonemptyB h.part hCT hCcard hJ_pasting
  have onePin : ∀ (p q s w : Fin G.n),
      [p, q, s, w].Nodup →
      ({p, q, s} : Finset (Fin G.n)) = C →
      w ∈ T →
      (¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
        X ∩ T = {p, q} ∧ Y ∩ T = {s, w} ∧
        (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
        (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)) →
      planar (Fin G.n) (addPin J w (insert p (insert q (A.filter (fun v => G.graph.Adj v w))))) := by
    intro p q s w hnd hCeq hwT hfail
    have hpqsw : (p ≠ q ∧ p ≠ s ∧ p ≠ w) ∧ (q ≠ s ∧ q ≠ w) ∧ s ≠ w := by
      simpa [List.nodup_cons, and_assoc, and_left_comm, and_comm] using hnd
    have hCsub : ({p, q, s} : Finset (Fin G.n)) ⊆ T := hCeq.symm ▸ hCT
    have hdisj4 : Disjoint A ({p, q, s, w} : Finset (Fin G.n)) := by
      refine Finset.disjoint_of_subset_right ?_ hAT
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hCsub (by simp)
      · exact hCsub (by simp)
      · exact hCsub (by simp)
      · exact hwT
    let r4 : Fin 4 → Fin G.n := fun i => ([p, s, q, w] : List (Fin G.n)).get i
    have hr4_inj : Function.Injective r4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [r4, hpqsw.1.1, hpqsw.1.2.1, hpqsw.1.2.2, hpqsw.2.1.1, hpqsw.2.1.2, hpqsw.2.2,
          hpqsw.1.1.symm, hpqsw.1.2.1.symm, hpqsw.1.2.2.symm, hpqsw.2.1.1.symm, hpqsw.2.1.2.symm, hpqsw.2.2.symm] at hij ⊢
    have hW4_eq : (univ : Finset (Fin 4)).image r4 = ({p, q, s, w} : Finset (Fin G.n)) := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [r4]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
    have hW4_sub : (univ : Finset (Fin 4)).image r4 ⊆ T := by
      rw [hW4_eq]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hCsub (by simp)
      · exact hCsub (by simp)
      · exact hCsub (by simp)
      · exact hwT
    have hnot4 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
        X ∩ T = {r4 0, r4 2} ∧ Y ∩ T = {r4 1, r4 3} ∧
        (∀ Z ∈ [X, Y], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) := by
      rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hZ⟩
      exact hfail ⟨X, Y, hX, hY, hXY, hXT, hYT, hZ X (by simp), hZ Y (by simp)⟩
    have hcone4 :=
      PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
        G A B T r4 h.conn h.card hr4_inj hW4_sub hAT (by rw [h.bdA]) h.sep h.nonemptyB hnot4 lit.route.web
    have hU4_eq : A ∪ (univ : Finset (Fin 4)).image r4 = insert w (A ∪ ({p, q, s} : Finset (Fin G.n))) := by
      rw [hW4_eq]; ext z; simp; tauto
    have hJ_iff' : ∀ u v : Fin G.n, J.Adj u v ↔
        u ∈ A ∪ ({p, q, s} : Finset (Fin G.n)) ∧ v ∈ A ∪ ({p, q, s} : Finset (Fin G.n)) ∧
        (((u ∈ A ∨ v ∈ A) ∧ G.graph.Adj u v) ∨
          (u ∈ ({p, q, s} : Finset (Fin G.n)) ∧ v ∈ ({p, q, s} : Finset (Fin G.n)) ∧ u ≠ v)) := by
      rw [hCeq]; exact hJ_iff
    dsimp only at hcone4
    rw [hU4_eq, hW4_eq] at hcone4
    exact PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin.four_wheel_contracts_to_triangle_core_with_retained_pin
      G A p q s w J hnd hdisj4 hJ_iff' hcone4
  have hpx := onePin a b c x
    (by simp [List.nodup_cons, hne.1.1, hne.1.2.1, hne.1.2.2.1, hne.2.1.1, hne.2.1.2.1, hne.2.2.1.1])
    rfl hxT hfail1
  have hpy := onePin b c a y
    (by simp [List.nodup_cons, hne.1.1.symm, hne.1.2.1.symm, hne.1.2.2.2, hne.2.1.1, hne.2.1.2.2, hne.2.2.1.2])
    (by ext z; simp [C]; tauto) hyT hfail2
  exact lit.whitney_paste A a b c x y J hnod hdisj5 h.connA hVcard hJ_iff hVconn hpx hpy

/-! ### Part 3: H5 (`close_h5`) -/

private theorem h5_rim_overlap_one_side {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G)
    (t : Fin 7 → Fin G.n) (hinj : Function.Injective t)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (a b c d e f g k : Fin 7)
    (hnd1 : [a, b, c, d].Nodup) (hnd2 : [e, f, g, k].Nodup)
    (hfail1 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {t a, t b} ∧ Y ∩ T = {t c, t d} ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y))
    (hfail2 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {t e, t f} ∧ Y ∩ T = {t g, t k} ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)) :
    3 ≤ (({a, b, c, d} : Finset (Fin 7)) ∩ {e, f, g, k}).card := by
  let r1 : Fin 4 → Fin G.n := ![t a, t c, t b, t d]
  let r2 : Fin 4 → Fin G.n := ![t e, t g, t f, t k]
  have mkWheel : ∀ (p q u v : Fin 7), [p, q, u, v].Nodup →
      (¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
        X ∩ T = {t p, t q} ∧ Y ∩ T = {t u, t v} ∧
        (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
        (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)) →
      let r : Fin 4 → Fin G.n := ![t p, t u, t q, t v]
      let D := (univ : Finset (Fin 4)).image r
      let U := A ∪ D
      let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n =>
        (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨ ∃ i : Fin 4, x = r i ∧ y = r (i + 1))
      Function.Injective r ∧ D = ({p, q, u, v} : Finset (Fin 7)).image t ∧ D ⊆ G.boundary A ∧
        planar (Option (Fin G.n)) (cone H D) := by
    intro p q u v hnd hfail
    have hpquv : (p ≠ q ∧ p ≠ u ∧ p ≠ v) ∧ (q ≠ u ∧ q ≠ v) ∧ u ≠ v := by
      simpa [List.nodup_cons, and_assoc, and_left_comm, and_comm] using hnd
    let r : Fin 4 → Fin G.n := ![t p, t u, t q, t v]
    have hr : Function.Injective r := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [r, hinj.eq_iff, hpquv.1.1, hpquv.1.2.1, hpquv.1.2.2, hpquv.2.1.1, hpquv.2.1.2, hpquv.2.2,
          hpquv.1.1.symm, hpquv.1.2.1.symm, hpquv.1.2.2.symm, hpquv.2.1.1.symm, hpquv.2.1.2.symm, hpquv.2.2.symm] at hij ⊢
    have hD : (univ : Finset (Fin 4)).image r = ({p, q, u, v} : Finset (Fin 7)).image t := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact ⟨p, Or.inl rfl, rfl⟩
        · exact ⟨u, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨q, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨v, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
      · rintro ⟨i, (rfl | rfl | rfl | rfl), rfl⟩
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
    have hDsubT : (univ : Finset (Fin 4)).image r ⊆ T := by
      rw [hD]
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact (hrange _).mpr ⟨i, rfl⟩
    have hnot : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
        X ∩ T = {r 0, r 2} ∧ Y ∩ T = {r 1, r 3} ∧
        (∀ Z ∈ [X, Y], ∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ Z) x y) := by
      rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hZ⟩
      exact hfail ⟨X, Y, hX, hY, hXY, hXT, hYT, hZ X (by simp), hZ Y (by simp)⟩
    refine ⟨hr, hD, h.bdA.symm ▸ hDsubT, ?_⟩
    exact PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
      G A B T r h.conn h.card hr hDsubT h.disjointA (by rw [h.bdA]) h.sep h.nonemptyB hnot lit.route.web
  obtain ⟨hr1, hD1, hD1sub, hcert1⟩ := mkWheel a b c d hnd1 hfail1
  obtain ⟨hr2, hD2, hD2sub, hcert2⟩ := mkWheel e f g k hnd2 hfail2
  have hover :=
    PaperFour.CriticalSixCertifiedFourRimOverlap.critical_six_certified_four_rim_overlap
      G A B r1 r2 h.crit h.conn h.sep h.nonemptyB (le_trans (by decide) h.cardA)
      (by rw [h.bdA]; exact h.card) hr1 hr2 hD1sub hD2sub
      (by
        intro E q hq hdis hcert
        have hb := PaperFour.CertifiedWheelEulerBudget.certified_wheel_euler_budget
          G E 4 q (Or.inr rfl) hq hdis hcert lit.route.euler
        omega)
      hcert1 hcert2
  have hI : ({a, b, c, d} : Finset (Fin 7)).image t ∩ ({e, f, g, k} : Finset (Fin 7)).image t =
      (({a, b, c, d} : Finset (Fin 7)) ∩ {e, f, g, k}).image t := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, hji⟩⟩
      exact ⟨i, ⟨hi, hinj hji ▸ hj⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hi'⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, ⟨i, hi', rfl⟩⟩
  rw [hD1, hD2, hI, Finset.card_image_of_injective _ hinj] at hover
  exact hover

private theorem h5_pasted_rim_one_side {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G)
    (t : Fin 7 → Fin G.n) (hinj : Function.Injective t)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (i : Fin 7) (hi : i = 4 ∨ i = 5)
    (hfail1 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {t 1, t 2} ∧ Y ∩ T = {t i, t 6} ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y))
    (hfail2 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {t 3, t 6} ∧ Y ∩ T = {t 2, t i} ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)) :
    let r := fun j : Fin 4 => t (([1, i, 3, 6] : List (Fin 7)).getD j.val 0)
    ∃ H : SimpleGraph (Fin G.n),
      (∀ j, H.Adj (r j) (r (j + 1))) ∧
      (∀ x ∈ A, ∀ y ∈ A, G.graph.Adj x y → H.Adj x y) ∧
      (∀ x ∈ A, ∀ j, G.graph.Adj x (r j) → H.Adj x (r j)) ∧
      (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥A) (↥I))),
        Nonempty (C21.Model J H) → ∃ k : Sum (↥A) (↥I) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) := by
  have hnod5 : [t 6, t i, t 2, t 1, t 3].Nodup := by
    rcases hi with rfl | rfl <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, hinj.eq_iff] <;>
      decide
  have hT5 : ∀ z ∈ [t 6, t i, t 2, t 1, t 3], z ∈ T := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact (hrange _).mpr ⟨_, rfl⟩
  have hf1 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {t 6, t i} ∧ Y ∩ T = {t 2, t 1} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) := by
    rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hXc, hYc⟩
    exact hfail1 ⟨Y, X, hY, hX, hXY.symm, by rw [hYT, Finset.pair_comm], by rw [hXT, Finset.pair_comm], hYc, hXc⟩
  have hf2 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {t i, t 2} ∧ Y ∩ T = {t 6, t 3} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) := by
    rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hXc, hYc⟩
    exact hfail2 ⟨Y, X, hY, hX, hXY.symm, by rw [hYT, Finset.pair_comm], by rw [hXT, Finset.pair_comm], hYc, hXc⟩
  have hpaste5 := two_disk_pasting_to_five_wheel h lit (t 6) (t i) (t 2) (t 1) (t 3) hnod5 hT5 hf1 hf2
  let r5a : Fin 5 → Fin G.n := ![t 6, t 1, t i, t 3, t 2]
  let r5 : Fin 5 → Fin G.n := ![t 2, t 6, t 1, t i, t 3]
  have hr5_inj : Function.Injective r5 := by
    intro a b hab
    rcases hi with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp [r5, hinj.eq_iff] at hab ⊢
  have hr5_notA : ∀ j : Fin 5, r5 j ∉ A := by
    intro j hjA
    have hjT : r5 j ∈ T := by
      fin_cases j <;> exact (hrange _).mpr ⟨_, rfl⟩
    exact Finset.disjoint_left.mp h.disjointA hjA hjT
  have hS5_eq : (univ : Finset (Fin 5)).image r5a = (univ : Finset (Fin 5)).image r5 := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j + 1, by fin_cases j <;> rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j - 1, by fin_cases j <;> rfl⟩
  let wheel := fun (k : ℕ) [NeZero k] (q : Fin k → Fin G.n) =>
    let S := (univ : Finset (Fin k)).image q
    let U := A ∪ S
    SimpleGraph.fromRel (fun u v : Option (Fin G.n) =>
      (∃ x y, u = some x ∧ v = some y ∧ x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨
      (∃ j : Fin k, u = some (q j) ∧ v = some (q (j + 1))) ∨
      (u = none ∧ ∃ x ∈ S, v = some x))
  have hwheel5_eq : cone (SimpleGraph.fromRel (fun u v : Fin G.n =>
      (u ∈ A ∪ (univ : Finset (Fin 5)).image r5a ∧ v ∈ A ∪ (univ : Finset (Fin 5)).image r5a ∧
        G.graph.Adj u v ∧ (u ∈ A ∨ v ∈ A)) ∨ ∃ j : Fin 5, u = r5a j ∧ v = r5a (j + 1)))
      ((univ : Finset (Fin 5)).image r5a) = wheel 5 r5 := by
    have hcyc_iff : ∀ u v : Fin G.n,
        (∃ j : Fin 5, u = r5a j ∧ v = r5a (j + 1)) ↔ (∃ j : Fin 5, u = r5 j ∧ v = r5 (j + 1)) := by
      intro u v
      constructor
      · rintro ⟨j, rfl, rfl⟩; exact ⟨j + 1, by fin_cases j <;> simp [r5a, r5]⟩
      · rintro ⟨j, rfl, rfl⟩; exact ⟨j - 1, by fin_cases j <;> simp [r5a, r5]⟩
    ext u v
    simp only [cone, wheel, SimpleGraph.fromRel_adj, hS5_eq]
    constructor
    · rintro ⟨hne, h1 | h1⟩
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, ⟨hxy, h2 | h2⟩⟩ | ⟨rfl, x, hx, rfl⟩
        · rcases h2 with h2 | h2
          · exact Or.inl (Or.inl ⟨x, y, rfl, rfl, h2⟩)
          · exact Or.inl (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc_iff x y).mp h2; exact ⟨j, rfl, rfl⟩)))
        · rcases h2 with h2 | h2
          · exact Or.inr (Or.inl ⟨y, x, rfl, rfl, h2⟩)
          · exact Or.inr (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc_iff y x).mp h2; exact ⟨j, rfl, rfl⟩)))
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩))
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, ⟨hxy, h2 | h2⟩⟩ | ⟨rfl, x, hx, rfl⟩
        · rcases h2 with h2 | h2
          · exact Or.inr (Or.inl ⟨x, y, rfl, rfl, h2⟩)
          · exact Or.inr (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc_iff x y).mp h2; exact ⟨j, rfl, rfl⟩)))
        · rcases h2 with h2 | h2
          · exact Or.inl (Or.inl ⟨y, x, rfl, rfl, h2⟩)
          · exact Or.inl (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc_iff y x).mp h2; exact ⟨j, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩))
    · rintro ⟨hne, h1 | h1⟩
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, x, hx, rfl⟩
        · exact Or.inl (Or.inl ⟨x, y, rfl, rfl, G.graph.ne_of_adj h2.2.2.1, Or.inl (Or.inl h2)⟩)
        · exact Or.inl (Or.inl ⟨r5 j, r5 (j + 1), rfl, rfl,
            fun he => hne (congrArg some he), Or.inl (Or.inr ((hcyc_iff _ _).mpr ⟨j, rfl, rfl⟩))⟩)
        · exact Or.inl (Or.inr ⟨rfl, x, hx, rfl⟩)
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, x, hx, rfl⟩
        · exact Or.inr (Or.inl ⟨x, y, rfl, rfl, G.graph.ne_of_adj h2.2.2.1, Or.inl (Or.inl h2)⟩)
        · exact Or.inr (Or.inl ⟨r5 j, r5 (j + 1), rfl, rfl,
            fun he => hne (congrArg some he.symm), Or.inl (Or.inr ((hcyc_iff _ _).mpr ⟨j, rfl, rfl⟩))⟩)
        · exact Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩)
  have hplan5 : planar (Option (Fin G.n)) (wheel 5 r5) := by
    rw [← hwheel5_eq]; exact hpaste5
  let s4 : Fin 4 → Fin G.n := fun j => ([r5 1, r5 2, r5 3, r5 4] : List (Fin G.n)).getD j.val (r5 1)
  have hplan4_s4 : planar (Option (Fin G.n)) (wheel 4 s4) :=
    PaperFour.FiveRimDeletePinWheelCertificate.five_rim_delete_pin_wheel_certificate
      G A r5 hr5_inj hr5_notA hplan5
  let r : Fin 4 → Fin G.n := fun j => t (([1, i, 3, 6] : List (Fin 7)).getD j.val 0)
  let Sr := (univ : Finset (Fin 4)).image r
  let Ur := A ∪ Sr
  let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n =>
    (x ∈ Ur ∧ y ∈ Ur ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨
      ∃ j : Fin 4, x = r j ∧ y = r (j + 1))
  have hSr_eq : (univ : Finset (Fin 4)).image s4 = Sr := by
    ext z
    simp only [Sr, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j - 1, by fin_cases j <;> rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j + 1, by fin_cases j <;> rfl⟩
  have hcyc4_iff : ∀ u v : Fin G.n,
      (∃ j : Fin 4, u = s4 j ∧ v = s4 (j + 1)) ↔ (∃ j : Fin 4, u = r j ∧ v = r (j + 1)) := by
    intro u v
    constructor
    · rintro ⟨j, rfl, rfl⟩; exact ⟨j - 1, by fin_cases j <;> simp [s4, r, r5]⟩
    · rintro ⟨j, rfl, rfl⟩; exact ⟨j + 1, by fin_cases j <;> simp [s4, r, r5]⟩
  have hcone4_eq : cone H Sr = wheel 4 s4 := by
    ext u v
    simp only [cone, wheel, H, Ur, SimpleGraph.fromRel_adj, hSr_eq]
    constructor
    · rintro ⟨hne, h1 | h1⟩
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, ⟨hxy, h2 | h2⟩⟩ | ⟨rfl, x, hx, rfl⟩
        · rcases h2 with h2 | h2
          · exact Or.inl (Or.inl ⟨x, y, rfl, rfl, h2⟩)
          · exact Or.inl (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc4_iff x y).mpr h2; exact ⟨j, rfl, rfl⟩)))
        · rcases h2 with h2 | h2
          · exact Or.inr (Or.inl ⟨y, x, rfl, rfl, h2⟩)
          · exact Or.inr (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc4_iff y x).mpr h2; exact ⟨j, rfl, rfl⟩)))
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩))
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, ⟨hxy, h2 | h2⟩⟩ | ⟨rfl, x, hx, rfl⟩
        · rcases h2 with h2 | h2
          · exact Or.inr (Or.inl ⟨x, y, rfl, rfl, h2⟩)
          · exact Or.inr (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc4_iff x y).mpr h2; exact ⟨j, rfl, rfl⟩)))
        · rcases h2 with h2 | h2
          · exact Or.inl (Or.inl ⟨y, x, rfl, rfl, h2⟩)
          · exact Or.inl (Or.inr (Or.inl (by obtain ⟨j, rfl, rfl⟩ := (hcyc4_iff y x).mpr h2; exact ⟨j, rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩))
    · rintro ⟨hne, h1 | h1⟩
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, x, hx, rfl⟩
        · exact Or.inl (Or.inl ⟨x, y, rfl, rfl, G.graph.ne_of_adj h2.2.2.1, Or.inl (Or.inl h2)⟩)
        · exact Or.inl (Or.inl ⟨s4 j, s4 (j + 1), rfl, rfl,
            fun he => hne (congrArg some he), Or.inl (Or.inr ((hcyc4_iff _ _).mp ⟨j, rfl, rfl⟩))⟩)
        · exact Or.inl (Or.inr ⟨rfl, x, hx, rfl⟩)
      · refine ⟨hne, ?_⟩
        rcases h1 with ⟨x, y, rfl, rfl, h2⟩ | ⟨j, rfl, rfl⟩ | ⟨rfl, x, hx, rfl⟩
        · exact Or.inr (Or.inl ⟨x, y, rfl, rfl, G.graph.ne_of_adj h2.2.2.1, Or.inl (Or.inl h2)⟩)
        · exact Or.inr (Or.inl ⟨s4 j, s4 (j + 1), rfl, rfl,
            fun he => hne (congrArg some he.symm), Or.inl (Or.inr ((hcyc4_iff _ _).mp ⟨j, rfl, rfl⟩))⟩)
        · exact Or.inr (Or.inr ⟨rfl, x, hx, rfl⟩)
  have hplan4 : planar (Option (Fin G.n)) (cone H Sr) := by
    rw [hcone4_eq]; exact hplan4_s4
  have hr_ne : ∀ j : Fin 4, r j ≠ r (j + 1) := by
    intro j
    rcases hi with rfl | rfl <;> fin_cases j <;> simp [r, hinj.eq_iff]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hr_ne j, Or.inl (Or.inr ⟨j, rfl, rfl⟩)⟩
  · intro x hx y hy hxy
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨G.graph.ne_of_adj hxy,
      Or.inl (Or.inl ⟨Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, hxy, Or.inl hx⟩)⟩
  · intro x hx j hxj
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨G.graph.ne_of_adj hxj,
      Or.inl (Or.inl ⟨Finset.mem_union_left _ hx,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩), hxj, Or.inl hx⟩)⟩
  · intro I J hJ
    exact PaperFour.CertifiedWheelMinorFourColour.certified_wheel_minor_four_colour
      G.n H Sr hplan4 lit.route.four (Sum (↥A) (↥I)) J hJ

theorem close_h5 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(1,2),(1,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) :=
    PaperFour.DenseLiterature.edge_list_ordered_iff E (by decide) hM
  refine PaperFour.CriticalSixHfiveCloseFromAlignedPastedRim.critical_six_hfive_close_from_aligned_pasted_rim
    G T A B s h.crit h.sep h.part h.bdA h.bdB hs hrange h.ind hE ?_ ?_ ?_
  · intro U hU a b c d e f g k hnd1 hnd2 hfail1 hfail2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hUA | hUB
    · rw [hUA] at hfail1 hfail2
      exact h5_rim_overlap_one_side h lit s hs hrange a b c d e f g k hnd1 hnd2 hfail1 hfail2
    · rw [hUB] at hfail1 hfail2
      exact h5_rim_overlap_one_side h.swap lit s hs hrange a b c d e f g k hnd1 hnd2 hfail1 hfail2
  · intro U hU
    have capSide : ∀ (X Y : Finset (Fin G.n)), DenseCut G T X Y →
        (({0, 3, 4, 5} : Finset (Fin 7)).filter (fun x => ¬ ∃ P Q : Finset (Fin G.n),
          P ⊆ X ∪ T ∧ Q ⊆ X ∪ T ∧ Disjoint P Q ∧ P ∩ T = {s 1, s 2} ∧ Q ∩ T = {s x, s 6} ∧
          (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
          (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v))).card ≤ 2 ∧
        (({0, 1, 4, 5} : Finset (Fin 7)).filter (fun x => ¬ ∃ P Q : Finset (Fin G.n),
          P ⊆ X ∪ T ∧ Q ⊆ X ∪ T ∧ Disjoint P Q ∧ P ∩ T = {s 3, s 6} ∧ Q ∩ T = {s 2, s x} ∧
          (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
          (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v))).card ≤ 2 := by
      intro X Y hXY
      have mkCap : ∀ (Widx : Finset (Fin 7)) (p0 p1 p2 : Fin 7) (P : Fin 7 → Prop),
          Widx.card = 4 →
          (∀ i ∈ Widx, ∀ j ∈ Widx, i ≠ j → G.graph.Adj (s i) (s j)) →
          [p0, p1, p2].Nodup →
          Disjoint Widx ({p0, p1, p2} : Finset (Fin 7)) →
          Widx ∪ {p0, p1, p2} = univ →
          (∀ x ∈ Widx, P x → ¬ ∃ C1 C2 : Finset (Fin G.n), C1 ⊆ X ∪ T ∧ C2 ⊆ X ∪ T ∧ Disjoint C1 C2 ∧
            C1 ∩ T = {s p0, s p1} ∧ C2 ∩ T = {s p2, s x} ∧
            (∀ Q ∈ [C1, C2], ∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v)) →
          (Widx.filter P).card ≤ 2 := by
        intro Widx p0 p1 p2 P hW4 hWcl hnd hdisj huniv hfail
        let W := Widx.image s
        let F := (Widx.filter P).image s
        let r : Fin 3 → Fin G.n := ![s p0, s p1, s p2]
        have hp : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
          simpa [List.nodup_cons, and_assoc] using hnd
        have hr_inj : Function.Injective r := by
          intro a b hab
          fin_cases a <;> fin_cases b <;>
            simp [r, hs.eq_iff, hp.1, hp.2.1, hp.2.2, hp.1.symm, hp.2.1.symm, hp.2.2.symm] at hab ⊢
        have hr_img : (univ : Finset (Fin 3)).image r = ({p0, p1, p2} : Finset (Fin 7)).image s := by
          ext z
          simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨a, rfl⟩; fin_cases a
            · exact ⟨p0, Or.inl rfl, rfl⟩
            · exact ⟨p1, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨p2, Or.inr (Or.inr rfl), rfl⟩
          · rintro ⟨a, (rfl | rfl | rfl), rfl⟩
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        have hWcard : W.card = 4 := by rw [Finset.card_image_of_injective _ hs, hW4]
        have hWr : Disjoint W ((univ : Finset (Fin 3)).image r) := by
          rw [hr_img, Finset.disjoint_left]
          intro z hz1 hz2
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz1
          obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hz2
          exact Finset.disjoint_left.mp hdisj hi (hs hij ▸ hj)
        have hTr : T = W ∪ (univ : Finset (Fin 3)).image r := by
          rw [hr_img, ← Finset.image_union, huniv]
          ext z; simp [hrange z]
        have hFW : F ⊆ W := Finset.image_subset_image (Finset.filter_subset _ _)
        have hWclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v := by
          intro u hu v hv huv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
          exact hWcl i hi j hj (fun hij => huv (congrArg s hij))
        have hFfail : ∀ x ∈ F, ¬ ∃ C1 C2 : Finset (Fin G.n), C1 ⊆ X ∪ T ∧ C2 ⊆ X ∪ T ∧ Disjoint C1 C2 ∧
            C1 ∩ T = {r 0, r 1} ∧ C2 ∩ T = {r 2, x} ∧
            (∀ Q ∈ [C1, C2], ∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v) := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact hfail i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
        have hcap := PaperFour.DenseLiterature.dense_single_side_clique_disk_cap
          hXY lit r hWcard hr_inj hWr hTr hFW hWclique hFfail
        rwa [Finset.card_image_of_injective _ hs] at hcap
      constructor
      · convert mkCap {0, 3, 4, 5} 1 2 6
          (fun x => ¬ ∃ P Q : Finset (Fin G.n), P ⊆ X ∪ T ∧ Q ⊆ X ∪ T ∧ Disjoint P Q ∧
            P ∩ T = {s 1, s 2} ∧ Q ∩ T = {s x, s 6} ∧
            (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
            (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v))
          (by decide) ?_ (by decide) (by decide) (by ext z; fin_cases z <;> simp) ?_
        · intro i hi j hj hij
          by_contra hna
          have hmem := (hM i j hij).mpr hna
          clear hna; revert i hi j hj hij hmem; decide
        · intro x _ hnp ⟨C1, C2, hC1, hC2, hdis, hT1, hT2, hconn⟩
          exact hnp ⟨C1, C2, hC1, hC2, hdis, hT1, by rw [hT2, Finset.pair_comm],
            hconn C1 (by simp), hconn C2 (by simp)⟩
      · convert mkCap {0, 1, 4, 5} 3 6 2
          (fun x => ¬ ∃ P Q : Finset (Fin G.n), P ⊆ X ∪ T ∧ Q ⊆ X ∪ T ∧ Disjoint P Q ∧
            P ∩ T = {s 3, s 6} ∧ Q ∩ T = {s 2, s x} ∧
            (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
            (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v))
          (by decide) ?_ (by decide) (by decide) (by ext z; fin_cases z <;> simp) ?_
        · intro i hi j hj hij
          by_contra hna
          have hmem := (hM i j hij).mpr hna
          clear hna; revert i hi j hj hij hmem; decide
        · intro x _ hnp ⟨C1, C2, hC1, hC2, hdis, hT1, hT2, hconn⟩
          exact hnp ⟨C1, C2, hC1, hC2, hdis, hT1, hT2, hconn C1 (by simp), hconn C2 (by simp)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hUA | hUB
    · rw [hUA]; exact capSide A B h
    · rw [hUB]; exact capSide B A h.swap
  · intro U hU i hi hfail1 hfail2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hUA | hUB
    · rw [hUA] at hfail1 hfail2 ⊢
      exact h5_pasted_rim_one_side h lit s hs hrange i hi hfail1 hfail2
    · rw [hUB] at hfail1 hfail2 ⊢
      exact h5_pasted_rim_one_side h.swap lit s hs hrange i hi hfail1 hfail2

/-! ### Part 4: H6 (`close_h6`) -/

private theorem h6_five_wheel_one_side {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G) (p q : Fin G.n) (r : Fin 5 → Fin G.n)
    (hpq : p ≠ q) (hr : Function.Injective r) (hrpq : ∀ i, r i ≠ p ∧ r i ≠ q)
    (hTS : T = insert p (insert q ((univ : Finset (Fin 5)).image r)))
    (hpAdj : ∀ x ∈ T, x ≠ p → G.graph.Adj p x)
    (hqAdj : ∀ x ∈ T, x ≠ q → G.graph.Adj q x)
    (hcycle : ∀ i j : Fin 5, G.graph.Adj (r i) (r j) ↔ i + 1 = j ∨ j + 1 = i) :
    let S := (univ : Finset (Fin 5)).image r
    let side := SimpleGraph.fromRel (fun x y : Fin G.n =>
      (x ∈ A ∪ S ∧ y ∈ A ∪ S ∧ G.graph.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨
        ∃ i : Fin 5, x = r i ∧ y = r (i + 1))
    planar (Option (Fin G.n)) (PaperFour.DenseLiterature.coneOn (Fin G.n) side S) := by
  have hobs := PaperFour.HsixOppositePairsObstruction.hsix_opposite_pairs_obstruction
    G T A B p q r h.crit h.card h.cut h.sep h.part h.nonemptyB h.connB h.bdB
    hr hpq hrpq hTS hpAdj hqAdj hcycle
  have hnod5 : [r 0, r 2, r 4, r 1, r 3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false, hr.eq_iff]
    decide
  have hT5 : ∀ z ∈ [r 0, r 2, r 4, r 1, r 3], z ∈ T := by
    intro z hz
    rw [hTS]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
  have hrT (i : Fin 5) : r i ∈ T := by
    rw [hTS]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hfail1 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {r 0, r 2} ∧ Y ∩ T = {r 4, r 1} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) := by
    rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hXc, hYc⟩
    have hXi := (PaperFour.DenseLiterature.carrier_iff_insert h.disjointA (hrT 0) (hrT 2)).mp ⟨hX, hXT⟩
    have hYi := (PaperFour.DenseLiterature.carrier_iff_insert h.disjointA (hrT 4) (hrT 1)).mp ⟨hY, hYT⟩
    exact hobs 3 ⟨Y, X, hXY.symm, hYi.1, hYi.2.1, hXi.1, hXi.2.1, hYi.2.2, hXi.2.2, hYc, hXc⟩
  have hfail2 : ¬ ∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {r 2, r 4} ∧ Y ∩ T = {r 0, r 3} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) := by
    rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hXc, hYc⟩
    have hXi := (PaperFour.DenseLiterature.carrier_iff_insert h.disjointA (hrT 2) (hrT 4)).mp ⟨hX, hXT⟩
    have hYi := (PaperFour.DenseLiterature.carrier_iff_insert h.disjointA (hrT 3) (hrT 0)).mp
      ⟨hY, by rw [hYT, Finset.pair_comm]⟩
    exact hobs 1 ⟨X, Y, hXY, hXi.1, hXi.2.1, hYi.1, hYi.2.1, hXi.2.2, hYi.2.2, hXc, hYc⟩
  have hpaste := two_disk_pasting_to_five_wheel h lit (r 0) (r 2) (r 4) (r 1) (r 3) hnod5 hT5 hfail1 hfail2
  have hreq : (![r 0, r 1, r 2, r 3, r 4] : Fin 5 → Fin G.n) = r := by
    funext i; fin_cases i <;> rfl
  simpa only [hreq] using hpaste

theorem close_h6 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let p := s 0
  let q := s 1
  let r : Fin 5 → Fin G.n := ![s 2, s 5, s 4, s 3, s 6]
  have hpq : p ≠ q := fun he => (by decide : (0 : Fin 7) ≠ 1) (hs he)
  have hr : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [r, hs.eq_iff] at hij ⊢
  have hrpq : ∀ i : Fin 5, r i ≠ p ∧ r i ≠ q := by
    intro i; fin_cases i <;> simp [r, p, q, hs.eq_iff]
  have hTS : T = insert p (insert q ((univ : Finset (Fin 5)).image r)) := by
    ext x
    rw [hrange x]
    simp only [p, q, r, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨0, rfl⟩)
      · exact Or.inr (Or.inr ⟨3, rfl⟩)
      · exact Or.inr (Or.inr ⟨2, rfl⟩)
      · exact Or.inr (Or.inr ⟨1, rfl⟩)
      · exact Or.inr (Or.inr ⟨4, rfl⟩)
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · fin_cases i <;> exact ⟨_, rfl⟩
  have hpAdj : ∀ x ∈ T, x ≠ p → G.graph.Adj p x := by
    intro x hx hxp
    obtain ⟨i, rfl⟩ := (hrange x).mp hx
    have h0i : (0 : Fin 7) ≠ i := fun he => hxp (congrArg s he.symm)
    by_contra hna
    have hm := (hM 0 i h0i).mpr hna
    clear hx hxp hna; revert i h0i hm; decide
  have hqAdj : ∀ x ∈ T, x ≠ q → G.graph.Adj q x := by
    intro x hx hxq
    obtain ⟨i, rfl⟩ := (hrange x).mp hx
    have h1i : (1 : Fin 7) ≠ i := fun he => hxq (congrArg s he.symm)
    by_contra hna
    have hm := (hM 1 i h1i).mpr hna
    clear hx hxq hna; revert i h1i hm; decide
  have hcycle : ∀ i j : Fin 5, G.graph.Adj (r i) (r j) ↔ i + 1 = j ∨ j + 1 = i := by
    let idx : Fin 5 → Fin 7 := ![2, 5, 4, 3, 6]
    have hri (i : Fin 5) : r i = s (idx i) := by fin_cases i <;> rfl
    intro i j
    rw [hri i, hri j]
    by_cases hij : i = j
    · subst hij
      refine ⟨fun h => (G.graph.loopless.irrefl _ h).elim, fun hc => ?_⟩
      exfalso; clear hri; revert i hc; decide
    · have hne : idx i ≠ idx j := by revert i j hij; decide
      constructor
      · intro hadj
        by_contra hnc
        have hm : (([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)).contains (idx i, idx j) ||
            ([(2,3),(3,5),(5,6),(4,6),(2,4)] : List (Fin 7 × Fin 7)).contains (idx j, idx i)) = true := by
          clear hadj hne; revert i j hij hnc; decide
        exact (hM (idx i) (idx j) hne).mp hm hadj
      · intro hc
        by_contra hna
        have hm := (hM (idx i) (idx j) hne).mpr hna
        clear hna hne hij; revert i j hc hm; decide
  have hplanA := h6_five_wheel_one_side h lit p q r hpq hr hrpq hTS hpAdj hqAdj hcycle
  have hplanB := h6_five_wheel_one_side h.swap lit p q r hpq hr hrpq hTS hpAdj hqAdj hcycle
  exact PaperFour.CriticalSixHsixTwoFiveWheelsClose.critical_six_hsix_two_five_wheels_close
    G A B T p q r h.crit h.sep h.part hpq hr hrpq hTS hcycle lit.disk_glue5 lit.route.four hplanA hplanB

/-! ### Part 5: H4 (`close_h4`) -/

private theorem cycle_pair_eq {V : Type*} [DecidableEq V] {x y p q : V}
    (hxy : x ≠ y) (hx : x ∈ ({p, q} : Finset V)) (hy : y ∈ ({p, q} : Finset V)) :
    ({x, y} : Finset V) = {p, q} := by
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hxy (hx.trans hy.symm)).elim
  · rw [hx, hy]
  · ext z; simp [hx, hy, or_comm]
  · exact (hxy (hx.trans hy.symm)).elim

private theorem cycle_three_adjacent :
    ∀ i j k : Fin 5, i ≠ j → k ≠ i → k ≠ j →
      (i + 1 = j ∨ j + 1 = i) ∨
      (i + 1 = k ∨ k + 1 = i) ∨ (j + 1 = k ∨ k + 1 = j) := by
  decide

private theorem cycle_small_palette {V : Type*} [DecidableEq V]
    (s : Fin 5 → V) (hs : Function.Injective s) (u : Fin 5 → Fin 4)
    (hu : ∀ i j, (i + 1 = j ∨ j + 1 = i) → u i ≠ u j)
    (hsmall : (univ.image u).card < 4) :
    ∃ P R : Finset V, P ⊆ univ.image s ∧ R ⊆ univ.image s ∧ P.card = 2 ∧ R.card = 2 ∧ P ≠ R ∧
      ∀ x y : Fin 5, x ≠ y →
        (u x = u y ↔ ({s x, s y} : Finset V) = P ∨ ({s x, s y} : Finset V) = R) := by
  have hfibre (i j : Fin 5) (hij : i ≠ j) (he : u i = u j)
      (k : Fin 5) (hk : u k = u i) : k = i ∨ k = j := by
    by_contra hn
    have hki : k ≠ i := fun h => hn (Or.inl h)
    have hkj : k ≠ j := fun h => hn (Or.inr h)
    rcases cycle_three_adjacent i j k hij hki hkj with h | h | h
    · exact hu i j h he
    · exact hu i k h hk.symm
    · exact hu j k h (he.symm.trans hk.symm)
  have collision (U : Finset (Fin 5)) (hU : (U.image u).card < U.card) :
      ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ u i = u j := by
    by_contra hn
    have hinj : Set.InjOn u ↑U := by
      intro i hi j hj he
      by_contra hne
      exact hn ⟨i, hi, j, hj, hne, he⟩
    have h := Finset.card_image_of_injOn hinj
    omega
  obtain ⟨i, _, j, _, hij, heij⟩ := collision univ (by
    rw [card_univ, Fintype.card_fin]; omega)
  let U := ((univ : Finset (Fin 5)).erase i).erase j
  have hU (x : Fin 5) : x ∈ U ↔ x ≠ i ∧ x ≠ j := by simp [U, and_comm]
  have hjmem : j ∈ (univ : Finset (Fin 5)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hUcard : U.card = 3 := by
    simp only [U, card_erase_of_mem hjmem, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hsub : U.image u ⊆ (univ.image u).erase (u i) := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    refine mem_erase.mpr ⟨?_, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
    intro he
    exact (hfibre i j hij heij x he).elim (hU x |>.mp hx |>.1) (hU x |>.mp hx |>.2)
  have himem : u i ∈ univ.image u := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem himem] at hle
  obtain ⟨k, hk, l, hl, hkl, hekl⟩ := collision U (by omega)
  have hlast : ((U.erase k).erase l).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hkl.symm, hl⟩), card_erase_of_mem hk, hUcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hlast
  have hrem (z : Fin 5) (hzi : u z ≠ u i) (hzk : u z ≠ u k) : z = w := by
    have hz : z ∈ (U.erase k).erase l :=
      mem_erase.mpr ⟨fun e => hzk ((congrArg u e).trans hekl.symm),
        mem_erase.mpr ⟨fun e => hzk (congrArg u e),
          (hU z).mpr ⟨fun e => hzi (congrArg u e),
            fun e => hzi ((congrArg u e).trans heij.symm)⟩⟩⟩
    simpa only [hw, mem_singleton] using hz
  have hpairsub (p q : Fin 5) : ({s p, s q} : Finset V) ⊆ univ.image s := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with hv | hv
    · exact mem_image.mpr ⟨p, mem_univ _, hv.symm⟩
    · exact mem_image.mpr ⟨q, mem_univ _, hv.symm⟩
  have hpairmem (p q z : Fin 5) (hz : z = p ∨ z = q) :
      s z ∈ ({s p, s q} : Finset V) := by
    rcases hz with hz | hz <;> simp [hz]
  have hcolour (p q z : Fin 5) (he : u p = u q)
      (hz : s z ∈ ({s p, s q} : Finset V)) : u z = u p := by
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hz | hz
    · exact congrArg u (hs hz)
    · exact (congrArg u (hs hz)).trans he.symm
  refine ⟨{s i, s j}, {s k, s l}, hpairsub i j, hpairsub k l,
    Finset.card_pair (fun h => hij (hs h)), Finset.card_pair (fun h => hkl (hs h)), ?_, ?_⟩
  · intro he
    have hmem : s k ∈ ({s i, s j} : Finset V) := by rw [he]; simp
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h
    · exact ((hU k).mp hk).1 (hs h)
    · exact ((hU k).mp hk).2 (hs h)
  · intro x y hxy
    constructor
    · intro h
      have hsxy : s x ≠ s y := fun he => hxy (hs he)
      by_cases hxi : u x = u i
      · exact Or.inl (cycle_pair_eq hsxy
          (hpairmem i j x (hfibre i j hij heij x hxi))
          (hpairmem i j y (hfibre i j hij heij y (h.symm.trans hxi))))
      by_cases hxk : u x = u k
      · exact Or.inr (cycle_pair_eq hsxy
          (hpairmem k l x (hfibre k l hkl hekl x hxk))
          (hpairmem k l y (hfibre k l hkl hekl y (h.symm.trans hxk))))
      exact (hxy ((hrem x hxi hxk).trans
        (hrem y (fun hy => hxi (h.trans hy)) (fun hy => hxk (h.trans hy))).symm)).elim
    · have of_pair (p q : Fin 5) (he : u p = u q)
          (hp : ({s x, s y} : Finset V) = {s p, s q}) : u x = u y := by
        have hx : s x ∈ ({s p, s q} : Finset V) := by rw [← hp]; simp
        have hy : s y ∈ ({s p, s q} : Finset V) := by rw [← hp]; simp
        exact (hcolour p q x he hx).trans (hcolour p q y he hy).symm
      rintro (h | h)
      · exact of_pair i j heij h
      · exact of_pair k l hekl h

/-- Pair-restricted version of `FiveCycleDoubleFixedPalette.five_cycle_double_fixed_palette`
(whose `hno3` only forbids triples of 2-element subsets of `T`). -/
private theorem five_cycle_double_fixed_palette_pairs
    (G : Graph) (B T : Finset (Fin G.n)) (a b : Fin G.n) (Q : Finset (Fin G.n))
    (s : Fin 5 → Fin G.n) (f : Fin G.n → Fin 6)
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hQ : Q.card = 2) (hQT : Q ⊆ T \ {a, b})
    (hs : Function.Injective s) (hrange : ∀ x, x ∈ T \ {a, b} ↔ ∃ i, s i = x)
    (hcycle : ∀ i j, G.graph.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) :
    let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) =>
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x, y} : Finset (Fin G.n)) ∈ m))
    exactOn {{a, b}, Q} f →
    (¬ ∃ g, exactOn {Q} g) →
    (∀ m : Finset (Finset (Fin G.n)), m.card = 3 → (∀ P ∈ m, P ⊆ T ∧ P.card = 2) → ¬ ∃ g, exactOn m g) →
    ∃ c : Fin 6, (∀ x ∈ T, f x ≠ c) ∧
      Within G.graph (fun x => x ∈ B ∪ T ∧ (f x = f a ∨ f x = c)) a b ∧
      (let H := (B ∪ T).filter (fun x => f x ≠ f a ∧ f x ≠ c)
       (∀ x, x ∈ H ∩ T ↔ ∃ i, s i = x) ∧
       (∃ g : Fin G.n → Fin 4, ∀ x ∈ H, ∀ y ∈ H, G.graph.Adj x y → g x ≠ g y) ∧
       (∀ g : Fin G.n → Fin 4, (∀ x ∈ H, ∀ y ∈ H, G.graph.Adj x y → g x ≠ g y) →
         ((univ : Finset (Fin 5)).image (fun i => g (s i))).card = 4)) := by
  intro exactOn hf hnoQ hno3
  obtain ⟨hproper, hef⟩ := hf
  let D := B ∪ T
  let S := T \ {a, b}
  have hTD : T ⊆ D := fun _ hx => mem_union_right _ hx
  have hS : S = univ.image s := by
    ext x
    exact (hrange x).trans ⟨fun ⟨i, hi⟩ => mem_image.mpr ⟨i, mem_univ _, hi⟩,
      fun hx => by obtain ⟨i, _, hi⟩ := mem_image.mp hx; exact ⟨i, hi⟩⟩
  have hScard : S.card = 5 := by
    rw [hS, Finset.card_image_of_injective _ hs, card_univ, Fintype.card_fin]
  have habcol : f a = f b := (hef a ha b hb hab).mpr (by simp)
  have haQ : a ∉ Q := fun h => (mem_sdiff.mp (hQT h)).2 (by simp)
  have hfaS (x : Fin G.n) (hx : x ∈ S) : f x ≠ f a := by
    obtain ⟨hxT, hxAB⟩ := mem_sdiff.mp hx
    have hxa : x ≠ a := fun he => hxAB (by simp [he])
    intro he
    have hp := (hef x hxT a ha hxa).mp he
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with hp | hp
    · exact hxAB (by rw [← hp]; simp)
    · exact haQ (by rw [← hp]; simp)
  obtain ⟨q, r, hqr, hQr⟩ := Finset.card_eq_two.mp hQ
  have hqS : q ∈ S := hQT (by simp [hQr])
  have hrS : r ∈ S := hQT (by simp [hQr])
  have hqrcol : f q = f r :=
    (hef q (mem_sdiff.mp hqS).1 r (mem_sdiff.mp hrS).1 hqr).mpr (by simp [hQr])
  have hImg : S.image f = (S.erase q).image f := by
    apply le_antisymm
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      by_cases he : x = q
      · exact mem_image.mpr ⟨r, mem_erase.mpr ⟨hqr.symm, hrS⟩,
          hqrcol.symm.trans (congrArg f he).symm⟩
      · exact mem_image.mpr ⟨x, mem_erase.mpr ⟨he, hx⟩, rfl⟩
    · intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨x, (mem_erase.mp hx).2, rfl⟩
  have hfT : T.image f ⊆ insert (f a) (S.image f) := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    by_cases hxAB : x ∈ ({a, b} : Finset _)
    · simp only [mem_insert, mem_singleton] at hxAB
      rcases hxAB with he | he
      · simp [he]
      · simp [he, habcol]
    · exact mem_insert_of_mem (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, hxAB⟩, rfl⟩)
  have hsmallT : (T.image f).card < 6 := by
    have hle := card_le_card hfT
    have himg : (S.image f).card ≤ 4 := by
      rw [hImg]
      have h : ((S.erase q).image f).card ≤ (S.erase q).card := card_image_le
      rw [card_erase_of_mem hqS, hScard] at h
      omega
    by_cases hm : f a ∈ S.image f
    · rw [insert_eq_of_mem hm] at hle; omega
    · rw [card_insert_of_notMem hm] at hle; omega
  have hspare : ∃ c : Fin 6, ∀ x ∈ T, f x ≠ c := by
    by_contra hn
    have he : T.image f = univ := by
      ext c
      simp only [mem_univ, iff_true]
      by_contra hc
      exact hn ⟨c, fun x hx h => hc (mem_image.mpr ⟨x, hx, h⟩)⟩
    rw [he, card_univ, Fintype.card_fin] at hsmallT
    omega
  obtain ⟨c, hcT⟩ := hspare
  have hpath : Within G.graph (fun x => x ∈ D ∧ (f x = f a ∨ f x = c)) a b := by
    by_contra hn
    have hswitch : ∃ g : Fin G.n → Fin 6,
        (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y) ∧
        g a = c ∧ (∀ x ∈ T, x ≠ a → g x = f x) := by
      by_cases hv : ∃ v ∈ D, f v = c
      · obtain ⟨v, hvD, hvc⟩ := hv
        have hav : f a ≠ f v := fun he => hcT a ha (he.trans hvc)
        obtain ⟨g, hg, hsw, hstay⟩ :=
          SwitchOne.switch_one G D f a v (hTD ha) hvD hav hproper
        refine ⟨g, hg, ?_, ?_⟩
        · have he := hsw a (hTD ha) (Within.refl ⟨hTD ha, Or.inl rfl⟩)
          simpa [hvc] using he
        · intro x hx hxa
          apply hstay x (hTD hx)
          intro p
          rw [hvc] at p
          rcases p.finish.2 with he | he
          · have hxb : x = b := by
              by_contra hne
              exact hfaS x (mem_sdiff.mpr ⟨hx, by simp [hxa, hne]⟩) he
            rw [hxb] at p
            exact hn p
          · exact hcT x hx he
      · let g : Fin G.n → Fin 6 := fun x => if x = a then c else f x
        refine ⟨g, ?_, by simp [g], ?_⟩
        · intro x hx y hy hadj
          have hxy : x ≠ y := fun he => hproper x hx y hy hadj (congrArg f he)
          have hxc : f x ≠ c := fun he => hv ⟨x, hx, he⟩
          have hyc : f y ≠ c := fun he => hv ⟨y, hy, he⟩
          by_cases hxa : x = a
          · have hya : y ≠ a := fun he => hxy (hxa.trans he.symm)
            simpa [g, hxa, hya] using hyc.symm
          · by_cases hya : y = a
            · simpa [g, hxa, hya] using hxc
            · simpa [g, hxa, hya] using hproper x hx y hy hadj
        · intro x _ hxa; simp [g, hxa]
    obtain ⟨g, hg, hga, hstayT⟩ := hswitch
    apply hnoQ
    refine ⟨g, hg, ?_⟩
    intro x hx y hy hxy
    by_cases hA : x = a ∨ y = a
    · have hneqQ : ({x, y} : Finset _) ≠ Q := by
        intro he
        apply haQ
        rw [← he]
        rcases hA with h | h <;> simp [h]
      have hgxy : g x ≠ g y := by
        rcases hA with h | h
        · rw [h, hga, hstayT y hy (fun hy' => hxy (h.trans hy'.symm))]
          exact (hcT y hy).symm
        · rw [h, hga, hstayT x hx (fun hx' => hxy (hx'.trans h.symm))]
          exact hcT x hx
      simp [hgxy, hneqQ]
    · have hxa : x ≠ a := fun he => hA (Or.inl he)
      have hya : y ≠ a := fun he => hA (Or.inr he)
      have hneqAB : ({x, y} : Finset _) ≠ {a, b} := by
        intro he
        have hm : a ∈ ({x, y} : Finset _) := by rw [he]; simp
        simp only [mem_insert, mem_singleton] at hm
        exact hm.elim (fun h => hxa h.symm) (fun h => hya h.symm)
      rw [hstayT x hx hxa, hstayT y hy hya, hef x hx y hy hxy]
      simp [hneqAB]
  let H := D.filter (fun x => f x ≠ f a ∧ f x ≠ c)
  have hH (x : Fin G.n) : x ∈ H ↔ x ∈ D ∧ (f x ≠ f a ∧ f x ≠ c) := mem_filter
  have hHS (x : Fin G.n) (hx : x ∈ T) : x ∈ H ↔ x ∈ S := by
    constructor
    · intro hh
      refine mem_sdiff.mpr ⟨hx, ?_⟩
      intro hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with he | he
      · exact ((hH x).mp hh).2.1 (congrArg f he)
      · exact ((hH x).mp hh).2.1 ((congrArg f he).trans habcol.symm)
    · intro hh
      exact (hH x).mpr ⟨hTD hx, hfaS x hh, hcT x hx⟩
  have hHT (x : Fin G.n) : x ∈ H ∩ T ↔ ∃ i, s i = x := by
    rw [mem_inter]
    exact ⟨fun ⟨hh, hx⟩ => (hrange x).mp ((hHS x hx).mp hh),
      fun he => by
        have hx := (hrange x).mpr he
        exact ⟨(hHS x (mem_sdiff.mp hx).1).mpr hx, (mem_sdiff.mp hx).1⟩⟩
  let L := ((univ : Finset (Fin 6)).erase (f a)).erase c
  have hL (d : Fin 6) : d ∈ L ↔ d ≠ f a ∧ d ≠ c := by simp [L, and_comm]
  have hcL : c ∈ (univ : Finset (Fin 6)).erase (f a) :=
    mem_erase.mpr ⟨(hcT a ha).symm, mem_univ _⟩
  have hLcard : L.card = 4 := by
    simp only [L, card_erase_of_mem hcL, card_erase_of_mem (mem_univ (f a)),
      card_univ, Fintype.card_fin]
  let e : Fin 4 ≃ ↥L := Fintype.equivOfCardEq (by simpa using hLcard.symm)
  have hcolourH : ∃ g : Fin G.n → Fin 4,
      ∀ x ∈ H, ∀ y ∈ H, G.graph.Adj x y → g x ≠ g y := by
    let g : Fin G.n → Fin 4 := fun x =>
      if hx : x ∈ H then e.symm ⟨f x, (hL _).mpr ((hH x).mp hx).2⟩ else 0
    refine ⟨g, ?_⟩
    intro x hx y hy hadj he
    have he' : e.symm ⟨f x, (hL _).mpr ((hH x).mp hx).2⟩ =
        e.symm ⟨f y, (hL _).mpr ((hH y).mp hy).2⟩ := by
      simpa [g, hx, hy] using he
    exact hproper x ((hH x).mp hx).1 y ((hH y).mp hy).1 hadj
      (congrArg Subtype.val (e.symm.injective he'))
  refine ⟨c, hcT, hpath, hHT, hcolourH, ?_⟩
  intro g hg
  let u : Fin 5 → Fin 4 := fun i => g (s i)
  change (univ.image u).card = 4
  have huH (i : Fin 5) : s i ∈ H := (mem_inter.mp ((hHT _).mpr ⟨i, rfl⟩)).1
  have hu (i j : Fin 5) (h : i + 1 = j ∨ j + 1 = i) : u i ≠ u j :=
    hg (s i) (huH i) (s j) (huH j) ((hcycle i j).mpr h)
  have hub : (univ.image u).card ≤ 4 := by
    calc _ ≤ (univ : Finset (Fin 4)).card := card_le_card (Finset.subset_univ _)
      _ = 4 := by simp
  by_contra hne
  obtain ⟨P, R, hP, hR, hP2, hR2, hPR, hpairs⟩ := cycle_small_palette s hs u hu (by omega)
  have hPS : P ⊆ S := by rw [hS]; exact hP
  have hRS : R ⊆ S := by rw [hS]; exact hR
  have hAP : ({a, b} : Finset _) ≠ P := by
    intro he
    exact (mem_sdiff.mp (hPS (show a ∈ P by rw [← he]; simp))).2 (by simp)
  have hAR : ({a, b} : Finset _) ≠ R := by
    intro he
    exact (mem_sdiff.mp (hRS (show a ∈ R by rw [← he]; simp))).2 (by simp)
  let m : Finset (Finset (Fin G.n)) := {{a, b}, P, R}
  have hmcard : m.card = 3 := by
    have h₁ : ({a, b} : Finset _) ∉ ({P, R} : Finset _) := by simp [hAP, hAR]
    have h₂ : P ∉ ({R} : Finset _) := by simp [hPR]
    simp only [m, card_insert_of_notMem h₁, card_insert_of_notMem h₂, card_singleton]
  have hmpairs : ∀ U ∈ m, U ⊆ T ∧ U.card = 2 := by
    intro U hU
    simp only [m, mem_insert, mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · refine ⟨?_, Finset.card_pair hab⟩
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · exact ⟨hPS.trans Finset.sdiff_subset, hP2⟩
    · exact ⟨hRS.trans Finset.sdiff_subset, hR2⟩
  let F : Fin G.n → Fin 6 := fun x => if x ∈ H then (e (g x)).val else f x
  have hFy (x : Fin G.n) (hx : x ∈ H) : F x = (e (g x)).val := by simp [F, hx]
  have hFn (x : Fin G.n) (hx : x ∉ H) : F x = f x := by simp [F, hx]
  have hEqH (x y : Fin G.n) (hx : x ∈ H) (hy : y ∈ H) :
      F x = F y ↔ g x = g y := by
    rw [hFy x hx, hFy y hy]
    exact ⟨fun he => e.injective (Subtype.ext he), fun he => by rw [he]⟩
  have hcross (x y : Fin G.n) (hx : x ∈ H) (hy : y ∉ H) (hyD : y ∈ D) :
      F x ≠ F y := by
    rw [hFy x hx, hFn y hy]
    have hpal := (hL _).mp (e (g x)).property
    by_cases he : f y = f a
    · rw [he]; exact hpal.1
    · have hc' : f y = c := by
        by_contra hc'
        exact hy ((hH y).mpr ⟨hyD, he, hc'⟩)
      rw [hc']; exact hpal.2
  apply hno3 m hmcard hmpairs
  refine ⟨F, ?_, ?_⟩
  · intro x hx y hy hadj
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · exact fun he => hg x hxH y hyH hadj ((hEqH x y hxH hyH).mp he)
    · exact hcross x y hxH hyH hy
    · exact (hcross y x hyH hxH hx).symm
    · rw [hFn x hxH, hFn y hyH]
      exact hproper x hx y hy hadj
  · intro x hx y hy hxy
    have hmem (U : Finset (Fin G.n)) (he : ({x, y} : Finset _) = U) :
        x ∈ U ∧ y ∈ U := by rw [← he]; simp
    have hpairH (U : Finset (Fin G.n)) (hU : U ⊆ S) (he : ({x, y} : Finset _) = U) :
        x ∈ H ∧ y ∈ H :=
      ⟨(hHS x hx).mpr (hU (hmem U he).1), (hHS y hy).mpr (hU (hmem U he).2)⟩
    have hpairN (he : ({x, y} : Finset _) = {a, b}) : x ∉ H ∧ y ∉ H :=
      ⟨fun h => (mem_sdiff.mp ((hHS x hx).mp h)).2 (hmem _ he).1,
       fun h => (mem_sdiff.mp ((hHS y hy).mp h)).2 (hmem _ he).2⟩
    simp only [m, mem_insert, mem_singleton]
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · have hAB : ({x, y} : Finset _) ≠ {a, b} := fun he => (hpairN he).1 hxH
      obtain ⟨i, hi⟩ := (hHT x).mp (mem_inter.mpr ⟨hxH, hx⟩)
      obtain ⟨j, hj⟩ := (hHT y).mp (mem_inter.mpr ⟨hyH, hy⟩)
      have hij : i ≠ j := fun he => hxy (hi.symm.trans ((congrArg s he).trans hj))
      rw [hEqH x y hxH hyH]
      simpa [u, hi, hj, hAB] using hpairs i j hij
    · have hAB : ({x, y} : Finset _) ≠ {a, b} := fun he => (hpairN he).1 hxH
      have hPX : ({x, y} : Finset _) ≠ P := fun he => hyH (hpairH P hPS he).2
      have hRX : ({x, y} : Finset _) ≠ R := fun he => hyH (hpairH R hRS he).2
      simp [hcross x y hxH hyH (hTD hy), hAB, hPX, hRX]
    · have hAB : ({x, y} : Finset _) ≠ {a, b} := fun he => (hpairN he).2 hyH
      have hPX : ({x, y} : Finset _) ≠ P := fun he => hxH (hpairH P hPS he).1
      have hRX : ({x, y} : Finset _) ≠ R := fun he => hxH (hpairH R hRS he).1
      simp [(hcross y x hyH hxH (hTD hx)).symm, hAB, hPX, hRX]
    · have hxAB : x ∈ ({a, b} : Finset _) := by
        by_contra hx'
        exact hxH ((hHS x hx).mpr (mem_sdiff.mpr ⟨hx, hx'⟩))
      have hyAB : y ∈ ({a, b} : Finset _) := by
        by_contra hy'
        exact hyH ((hHS y hy).mpr (mem_sdiff.mpr ⟨hy, hy'⟩))
      have he := cycle_pair_eq hxy hxAB hyAB
      have hff := (hef x hx y hy hxy).mpr (by simp [he])
      simp [hFn x hxH, hFn y hyH, hff, he]

private theorem h4_close_oriented {G : Graph} {T X Y : Finset (Fin G.n)}
    (h : DenseCut G T X Y) (lit : Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (w : List (List (Fin 7 × Fin 7))) :
    let E : List (Fin 7 × Fin 7) := [(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
    let S := (w.map List.toFinset).toFinset
    let linkedY := fun (m : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ m, L e ⊆ Y ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
          (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧
        (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p))
    let owns' := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) =>
      ∃ f : Fin G.n → Fin 6,
        (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        (∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ m))
    (∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j)) →
    w ≠ [] →
    (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true →
    w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1, e.2])).Nodup) &&
      x.all (fun e => E.contains e)) = true →
    E.all (fun q => E.all (fun e => E.all (fun p =>
      !decide [q.1, q.2, e.1, e.2, p.1, p.2].Nodup ||
        w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true →
    (∀ q ∈ E, ∀ e ∈ E, [q.1, q.2, e.1, e.2].Nodup →
      ∃ i j k : Fin 7, [q.1, q.2, e.1, e.2, i, j, k].Nodup ∧ (i, j) ∈ E ∧
        ∃ u ∈ [q.1, q.2, e.1, e.2], (k, u) ∈ E ∨ (u, k) ∈ E) →
    (∀ q ∈ E, ∀ e ∈ E, [q.1, q.2, e.1, e.2].Nodup →
      ∃ P Q : Finset (Fin G.n), Disjoint P Q ∧ s q.1 ∈ P ∧ s q.2 ∈ P ∧ s e.1 ∈ Q ∧ s e.2 ∈ Q ∧
        P ⊆ insert (s q.1) (insert (s q.2) Y) ∧ Q ⊆ insert (s e.1) (insert (s e.2) Y) ∧
        (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v)) →
    (∀ m ∈ S, ¬ linkedY m) →
    (∀ m ∈ S, owns' X m) →
    (∀ q : Finset (Fin 7 × Fin 7), q.card = 2 → (∃ m ∈ S, q ⊆ m) → owns' Y q ∧ ¬ owns' X q) →
    False := by
  intro E S linkedY owns' hE hw_ne hzip hentries hcover homit hlinkY hnoY hownsX hownsY
  have hdecode :=
    (PaperFour.CutExchangeDecode.cut_exchange_decode G s E w hE hw_ne hzip hentries hcover).2.1
  -- Any disjoint triple in `E` is equal to some `m ∈ S`.
  have htriple_in_S : ∀ e1 ∈ E, ∀ e2 ∈ E, ∀ e3 ∈ E,
      [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2].Nodup → ({e1, e2, e3} : Finset (Fin 7 × Fin 7)) ∈ S := by
    intro e1 he1 e2 he2 e3 he3 hnd
    have h1 := List.all_eq_true.mp hcover e1 he1
    have h2 := List.all_eq_true.mp h1 e2 he2
    have h3 := List.all_eq_true.mp h2 e3 he3
    rw [decide_eq_true hnd] at h3
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      List.contains_iff_mem] at h3
    obtain ⟨xs, hxs_w, ⟨h1xs, h2xs⟩, h3xs⟩ := h3
    have hxsS : xs.toFinset ∈ S := by
      simp only [S, List.mem_toFinset, List.mem_map]
      exact ⟨xs, hxs_w, rfl⟩
    have hcard_xs : xs.toFinset.card = 3 := (hdecode xs.toFinset).mp hxsS |>.1
    have h12 : e1 ≠ e2 := by
      intro he; subst he
      simp [List.nodup_cons] at hnd
    have h13 : e1 ≠ e3 := by
      intro he; subst he
      simp [List.nodup_cons] at hnd
    have h23 : e2 ≠ e3 := by
      intro he; subst he
      simp [List.nodup_cons] at hnd
    have hsub : ({e1, e2, e3} : Finset (Fin 7 × Fin 7)) ⊆ xs.toFinset := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    have hcard3 : ({e1, e2, e3} : Finset (Fin 7 × Fin 7)).card = 3 := by
      simp [h12, h13, h23]
    have heq : ({e1, e2, e3} : Finset (Fin 7 × Fin 7)) = xs.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]; exact hxsS
  -- Convert between `owns'` and `HfourSingleAndFiveCycleDouble`'s `owns`.
  let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) =>
    ∃ f : Fin G.n → Fin 6,
      (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      E.toFinset.filter (fun e => f (s e.1) = f (s e.2)) = m
  have owns_iff : ∀ (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)),
      m ⊆ E.toFinset → (owns U m ↔ owns' U m) := by
    intro U m hmE
    constructor
    · rintro ⟨f, hf, hfilt⟩
      refine ⟨f, hf, fun i j hij => ?_⟩
      constructor
      · intro hfeq
        have hna : ¬ G.graph.Adj (s i) (s j) := fun hadj =>
          hf (s i) (Finset.mem_union_right _ ((hrange _).mpr ⟨i, rfl⟩))
            (s j) (Finset.mem_union_right _ ((hrange _).mpr ⟨j, rfl⟩)) hadj hfeq
        have heE : (i, j) ∈ E := (hE i j).mpr ⟨hij, hna⟩
        rw [← hfilt]
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heE, hfeq⟩
      · intro hmem
        rw [← hfilt] at hmem
        exact (Finset.mem_filter.mp hmem).2
    · rintro ⟨f, hf, heq⟩
      refine ⟨f, hf, ?_⟩
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨heE, hfeq⟩
        exact (heq i j ((hE i j).mp heE).1).mp hfeq
      · intro hmem
        have heE : (i, j) ∈ E := List.mem_toFinset.mp (hmE hmem)
        exact ⟨heE, (heq i j ((hE i j).mp heE).1).mpr hmem⟩
  -- Every disjoint pair in `E` is owned by `Y` and not owned by `X`.
  have hDouble : ∀ p ∈ E, ∀ q ∈ E, [p.1, p.2, q.1, q.2].Nodup →
      owns Y {p, q} ∧ ¬ owns X {p, q} := by
    intro p hp q hq hnd
    obtain ⟨i, j, k, hnd7, hijE, _⟩ := homit p hp q hq hnd
    have hnd6 : [p.1, p.2, q.1, q.2, i, j].Nodup := by
      simp [List.nodup_cons] at hnd7 ⊢; tauto
    have hmS : ({p, q, (i, j)} : Finset (Fin 7 × Fin 7)) ∈ S :=
      htriple_in_S p hp q hq (i, j) hijE hnd6
    have hpq_ne : p ≠ q := by
      intro he; subst he; simp [List.nodup_cons] at hnd
    have hcard2 : ({p, q} : Finset (Fin 7 × Fin 7)).card = 2 := Finset.card_pair hpq_ne
    have hsub : ({p, q} : Finset (Fin 7 × Fin 7)) ⊆ {p, q, (i, j)} := by
      intro e he; simp only [mem_insert, mem_singleton] at he ⊢; tauto
    have hsubE : ({p, q} : Finset (Fin 7 × Fin 7)) ⊆ E.toFinset := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    have hown := hownsY {p, q} hcard2 ⟨_, hmS, hsub⟩
    exact ⟨(owns_iff Y _ hsubE).mpr hown.1, fun hX => hown.2 ((owns_iff X _ hsubE).mp hX)⟩
  -- Build the 4-root model on `R = {2, 4, 5, 6}` through `Y`.
  have h26 : G.graph.Adj (s 2) (s 6) := by
    by_contra hna
    have hm := (hE 2 6).mpr ⟨by decide, hna⟩
    revert hm; decide
  have h45 : G.graph.Adj (s 4) (s 5) := by
    by_contra hna
    have hm := (hE 4 5).mpr ⟨by decide, hna⟩
    revert hm; decide
  have hModel0 :=
    PaperFour.FourRootModelFromNonedgePairingRequests.four_root_model_from_nonedge_pairing_requests
      G s Y 2 4 5 6 hs
      (fun i hiY => Finset.disjoint_left.mp h.disjointB hiY ((hrange _).mpr ⟨i, rfl⟩))
      h.connB
      (fun i => by obtain ⟨y, hy, hadj⟩ := h.hitB (s i) ((hrange _).mpr ⟨i, rfl⟩); exact ⟨y, hy, hadj.symm⟩)
      (by decide)
      (Or.inr (Or.inr ⟨h26, h45⟩))
      (fun _ _ => hlinkY (2, 4) (by decide) (5, 6) (by decide) (by decide))
      (fun _ _ => hlinkY (2, 5) (by decide) (4, 6) (by decide) (by decide))
      (fun hna _ => (hna h26).elim)
  have hReq : ([2, 4, 5, 6] : List (Fin 7)).toFinset = ({2, 4, 5, 6} : Finset (Fin 7)) := by decide
  rw [hReq] at hModel0
  -- Extract `p, q`, `owns X {q}`, `owns Y {p, q}`, and the 5-cycle `σ` on `T \ {s p.1, s p.2}`.
  have hdisjYXT : Disjoint Y (X ∪ T) := Finset.disjoint_union_right.mpr ⟨h.sep.1.symm, h.disjointB⟩
  obtain ⟨p, q, hpL, hqE, hnd_pq, hownX_q, hownY_pq, σ, hσ_inj, hσ_ran, hσ_adj⟩ :=
    PaperFour.HfourSingleAndFiveCycleDouble.hfour_single_and_five_cycle_double
      G X Y T s h.crit hs hrange hdisjYXT h.nonemptyB h.ind hE hDouble hModel0
  have hpE : p ∈ E := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpL
    rcases hpL with rfl | rfl | rfl | rfl <;> decide
  have hplt : p.1 < p.2 := ((hE p.1 p.2).mp hpE).1
  have hqlt : q.1 < q.2 := ((hE q.1 q.2).mp hqE).1
  let a := s p.1
  let b := s p.2
  let Q : Finset (Fin G.n) := {s q.1, s q.2}
  let s5 : Fin 5 → Fin G.n := fun i => s (σ i)
  have haT : a ∈ T := (hrange _).mpr ⟨p.1, rfl⟩
  have hbT : b ∈ T := (hrange _).mpr ⟨p.2, rfl⟩
  have hab : a ≠ b := fun he => (ne_of_lt hplt) (hs he)
  have hQ2 : Q.card = 2 := Finset.card_pair (fun he => (ne_of_lt hqlt) (hs he))
  have hQT : Q ⊆ T \ {a, b} := by
    intro z hz
    simp only [Q, mem_insert, mem_singleton] at hz
    have hnd' : (p.1 ≠ p.2 ∧ p.1 ≠ q.1 ∧ p.1 ≠ q.2) ∧ (p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ q.1 ≠ q.2 := by
      simpa [List.nodup_cons, and_assoc, and_left_comm, and_comm] using hnd_pq
    rcases hz with rfl | rfl
    · refine Finset.mem_sdiff.mpr ⟨(hrange _).mpr ⟨q.1, rfl⟩, ?_⟩
      simp [a, b, hs.eq_iff, hnd'.1.2.1.symm, hnd'.2.1.1.symm]
    · refine Finset.mem_sdiff.mpr ⟨(hrange _).mpr ⟨q.2, rfl⟩, ?_⟩
      simp [a, b, hs.eq_iff, hnd'.1.2.2.symm, hnd'.2.1.2.symm]
  have hs5_inj : Function.Injective s5 := hs.comp hσ_inj
  have hs5_ran : ∀ x, x ∈ T \ {a, b} ↔ ∃ i : Fin 5, s5 i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxT, hxab⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨i, rfl⟩ := (hrange x).mp hxT
      have hi1 : i ≠ p.1 := fun he => hxab (by simp [a, he])
      have hi2 : i ≠ p.2 := fun he => hxab (by simp [b, he])
      obtain ⟨j, hj⟩ := (hσ_ran i).mp ⟨hi1, hi2⟩
      exact ⟨j, congrArg s hj⟩
    · rintro ⟨j, rfl⟩
      have hne := (hσ_ran (σ j)).mpr ⟨j, rfl⟩
      refine Finset.mem_sdiff.mpr ⟨(hrange _).mpr ⟨σ j, rfl⟩, ?_⟩
      simp [a, b, s5, hs.eq_iff, hne.1, hne.2]
  -- Helper: glue two colourings with identical partition on `T` for a contradiction.
  have glue_contra : ∀ (fX fY : Fin G.n → Fin 6),
      (∀ x ∈ X ∪ T, ∀ y ∈ X ∪ T, G.graph.Adj x y → fX x ≠ fX y) →
      (∀ x ∈ Y ∪ T, ∀ y ∈ Y ∪ T, G.graph.Adj x y → fY x ≠ fY y) →
      (∀ x ∈ T, ∀ y ∈ T, fX x = fX y ↔ fY x = fY y) → False := by
    intro fX fY hfX hfY heqT
    have hnotY : ∀ x, x ∉ Y → x ∈ X ∪ T := by
      intro x hxY
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_left _ hxX
      · exact Finset.mem_union_right _ ((h.part x).mpr ⟨hxX, hxY⟩)
    have hnotX : ∀ x, x ∉ X → x ∈ Y ∪ T := by
      intro x hxX
      by_cases hxY : x ∈ Y
      · exact Finset.mem_union_left _ hxY
      · exact Finset.mem_union_right _ ((h.part x).mpr ⟨hxX, hxY⟩)
    have hcol : G.graph.Colorable 6 :=
      PaperFour.Glue.partition_glue G 6 X Y fX fY h.sep
        (fun x hx y hy => hfX x (hnotY x hx) y (hnotY y hy))
        (fun x hx y hy => hfY x (hnotX x hx) y (hnotX y hy))
        (fun x hxX hxY y hyX hyY =>
          heqT x ((h.part x).mpr ⟨hxX, hxY⟩) y ((h.part y).mpr ⟨hyX, hyY⟩))
    exact ((C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp h.crit)).1 hcol
  -- Helper: convert `f` with `E.toFinset.filter ... = m` to `exactOn`.
  have filter_to_exactOn : ∀ (U : Finset (Fin G.n)) (f : Fin G.n → Fin 6) (m : Finset (Fin 7 × Fin 7)),
      (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) →
      E.toFinset.filter (fun e => f (s e.1) = f (s e.2)) = m →
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        (f x = f y ↔ ({x, y} : Finset (Fin G.n)) ∈ m.image (fun e => ({s e.1, s e.2} : Finset (Fin G.n)))) := by
    intro U f m hf hfilt x hx y hy hxy
    obtain ⟨i, rfl⟩ := (hrange x).mp hx
    obtain ⟨j, rfl⟩ := (hrange y).mp hy
    have hij : i ≠ j := fun he => hxy (congrArg s he)
    have hpair_eq : ∀ (a' b' : Fin 7) (e : Fin 7 × Fin 7),
        a' < b' → e ∈ E → (({s a', s b'} : Finset (Fin G.n)) = {s e.1, s e.2} ↔ (a', b') = e) := by
      intro a' b' e hab' heE
      have helt : e.1 < e.2 := ((hE e.1 e.2).mp heE).1
      constructor
      · intro hpeq
        have h1 : s a' ∈ ({s e.1, s e.2} : Finset (Fin G.n)) := hpeq ▸ by simp
        have h2 : s b' ∈ ({s e.1, s e.2} : Finset (Fin G.n)) := hpeq ▸ by simp
        simp only [mem_insert, mem_singleton, hs.eq_iff] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
        · exact (ne_of_lt hab' h2.symm).elim
        · exact Prod.ext rfl h2
        · exact (not_lt.mpr (le_of_lt helt) (h2 ▸ hab')).elim
        · exact (ne_of_lt hab' h2.symm).elim
      · rintro rfl; rfl
    constructor
    · intro hfeq
      have hna : ¬ G.graph.Adj (s i) (s j) := fun hadj =>
        hf (s i) (Finset.mem_union_right _ hx) (s j) (Finset.mem_union_right _ hy) hadj hfeq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have heE : (i, j) ∈ E := (hE i j).mpr ⟨hlt, hna⟩
        have hmem : (i, j) ∈ m := hfilt ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heE, hfeq⟩
        exact Finset.mem_image.mpr ⟨(i, j), hmem, rfl⟩
      · have heE : (j, i) ∈ E := (hE j i).mpr ⟨hgt, fun hadj => hna hadj.symm⟩
        have hmem : (j, i) ∈ m := hfilt ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr heE, hfeq.symm⟩
        exact Finset.mem_image.mpr ⟨(j, i), hmem, Finset.pair_comm (s j) (s i)⟩
    · intro hmem
      obtain ⟨e, hem, heq⟩ := Finset.mem_image.mp hmem
      have he_filt := hfilt ▸ hem
      have hfe : f (s e.1) = f (s e.2) := (Finset.mem_filter.mp he_filt).2
      have h1 : s i ∈ ({s e.1, s e.2} : Finset (Fin G.n)) := heq ▸ by simp
      have h2 : s j ∈ ({s e.1, s e.2} : Finset (Fin G.n)) := heq ▸ by simp
      simp only [mem_insert, mem_singleton, hs.eq_iff] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact (hij rfl).elim
      · exact hfe
      · exact hfe.symm
      · exact (hij rfl).elim
  obtain ⟨f, hfY, hfY_filt⟩ := hownY_pq
  have hf_exact : (∀ x ∈ Y ∪ T, ∀ y ∈ Y ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ ({x, y} : Finset (Fin G.n)) ∈ ({{a, b}, Q} : Finset _))) := by
    refine ⟨hfY, fun x hx y hy hxy => ?_⟩
    have h1 := filter_to_exactOn Y f {p, q} hfY hfY_filt x hx y hy hxy
    simpa [a, b, Q] using h1
  have hnoQ : ¬ ∃ g : Fin G.n → Fin 6,
      (∀ x ∈ Y ∪ T, ∀ y ∈ Y ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x, y} : Finset (Fin G.n)) ∈ ({Q} : Finset _))) := by
    rintro ⟨g, hgY, hgeq⟩
    obtain ⟨fX, hfX, hfX_filt⟩ := hownX_q
    refine glue_contra fX g hfX hgY (fun x hx y hy => ?_)
    by_cases hxy : x = y
    · subst hxy; simp
    · have h1 := filter_to_exactOn X fX {q} hfX hfX_filt x hx y hy hxy
      simpa [Q] using h1.trans (hgeq x hx y hy hxy).symm
  have hno3 : ∀ m : Finset (Finset (Fin G.n)), m.card = 3 → (∀ P ∈ m, P ⊆ T ∧ P.card = 2) →
      ¬ ∃ g : Fin G.n → Fin 6,
        (∀ x ∈ Y ∪ T, ∀ y ∈ Y ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
        (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x, y} : Finset (Fin G.n)) ∈ m)) := by
    rintro m hm3 hmpairs ⟨g, hgY, hgeq⟩
    let m' : Finset (Fin 7 × Fin 7) := E.toFinset.filter (fun e => g (s e.1) = g (s e.2))
    have hE_fs : ∀ i j : Fin 7, (i, j) ∈ E.toFinset ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) := by
      intro i j; rw [List.mem_toFinset]; exact hE i j
    have hgT : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → g x ≠ g y :=
      fun x hx y hy => hgY x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
    obtain ⟨_, _, hm'_disj, _⟩ :=
      PaperFour.CutColourMatching.cut_colour_matching G T s E.toFinset g hs hrange hE_fs h.ind hgT
    have hm_img : m'.image (fun e => ({s e.1, s e.2} : Finset (Fin G.n))) = m := by
      ext P
      constructor
      · intro hP
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨heE, hge⟩ := Finset.mem_filter.mp he
        have helt : e.1 < e.2 := ((hE e.1 e.2).mp (List.mem_toFinset.mp heE)).1
        exact (hgeq (s e.1) ((hrange _).mpr ⟨e.1, rfl⟩) (s e.2) ((hrange _).mpr ⟨e.2, rfl⟩)
          (fun h => ne_of_lt helt (hs h))).mp hge
      · intro hP
        obtain ⟨hPT, hP2⟩ := hmpairs P hP
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hP2
        have hxT : x ∈ T := hPT (by simp)
        have hyT : y ∈ T := hPT (by simp)
        have hge : g x = g y := (hgeq x hxT y hyT hxy).mpr hP
        have hna : ¬ G.graph.Adj x y := fun hadj => hgT x hxT y hyT hadj hge
        obtain ⟨i, rfl⟩ := (hrange x).mp hxT
        obtain ⟨j, rfl⟩ := (hrange y).mp hyT
        have hij : i ≠ j := fun he => hxy (congrArg s he)
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hE i j).mpr ⟨hlt, hna⟩), hge⟩, rfl⟩
        · refine Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hE j i).mpr ⟨hgt, fun ha => hna ha.symm⟩), hge.symm⟩, Finset.pair_comm (s j) (s i)⟩
    have hm'_le : 3 ≤ m'.card := by
      rw [← hm3, ← hm_img]
      exact Finset.card_image_le
    have hm'_le3 : m'.card ≤ 3 :=
      (PaperFour.CutColourMatching.cut_colour_matching G T s E.toFinset g hs hrange hE_fs h.ind hgT).2.1
    have hm'_card3 : m'.card = 3 := by omega
    obtain ⟨e1, e2, e3, h12, h13, h23, hm'_eq⟩ := Finset.card_eq_three.mp hm'_card3
    have he1m : e1 ∈ m' := by rw [hm'_eq]; simp
    have he2m : e2 ∈ m' := by rw [hm'_eq]; simp
    have he3m : e3 ∈ m' := by rw [hm'_eq]; simp
    have he1E : e1 ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp he1m).1
    have he2E : e2 ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp he2m).1
    have he3E : e3 ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp he3m).1
    have hdis12 := hm'_disj e1 he1m e2 he2m h12
    have hdis13 := hm'_disj e1 he1m e3 he3m h13
    have hdis23 := hm'_disj e2 he2m e3 he3m h23
    have hnd6 : [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2].Nodup := by
      have hl1 : e1.1 ≠ e1.2 := ne_of_lt ((hE e1.1 e1.2).mp he1E).1
      have hl2 : e2.1 ≠ e2.2 := ne_of_lt ((hE e2.1 e2.2).mp he2E).1
      have hl3 : e3.1 ≠ e3.2 := ne_of_lt ((hE e3.1 e3.2).mp he3E).1
      have d12 := Finset.disjoint_left.mp hdis12
      have d13 := Finset.disjoint_left.mp hdis13
      have d23 := Finset.disjoint_left.mp hdis23
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      refine ⟨⟨hl1,
               fun h => d12 (a := e1.1) (by simp) (by simp [h]), fun h => d12 (a := e1.1) (by simp) (by simp [h]),
               fun h => d13 (a := e1.1) (by simp) (by simp [h]), fun h => d13 (a := e1.1) (by simp) (by simp [h])⟩,
              ⟨fun h => d12 (a := e1.2) (by simp) (by simp [h]), fun h => d12 (a := e1.2) (by simp) (by simp [h]),
               fun h => d13 (a := e1.2) (by simp) (by simp [h]), fun h => d13 (a := e1.2) (by simp) (by simp [h])⟩,
              ⟨hl2,
               fun h => d23 (a := e2.1) (by simp) (by simp [h]), fun h => d23 (a := e2.1) (by simp) (by simp [h])⟩,
              ⟨fun h => d23 (a := e2.2) (by simp) (by simp [h]), fun h => d23 (a := e2.2) (by simp) (by simp [h])⟩, hl3⟩
    have hm'_S : m' ∈ S := by
      rw [hm'_eq]; exact htriple_in_S e1 he1E e2 he2E e3 he3E hnd6
    obtain ⟨fX, hfX, hfX_eq⟩ := hownsX m' hm'_S
    have hm'_subE : m' ⊆ E.toFinset := Finset.filter_subset _ _
    have hfX_filt : E.toFinset.filter (fun e => fX (s e.1) = fX (s e.2)) = m' := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨heE, hfeq⟩; exact (hfX_eq i j ((hE i j).mp heE).1).mp hfeq
      · intro hmem
        have heE := List.mem_toFinset.mp (hm'_subE hmem)
        exact ⟨heE, (hfX_eq i j ((hE i j).mp heE).1).mpr hmem⟩
    refine glue_contra fX g hfX hgY (fun x hx y hy => ?_)
    by_cases hxy : x = y
    · subst hxy; simp
    · have h1 := filter_to_exactOn X fX m' hfX hfX_filt x hx y hy hxy
      rw [hm_img] at h1
      exact h1.trans (hgeq x hx y hy hxy).symm
  -- Apply `five_cycle_double_fixed_palette_pairs`!
  obtain ⟨c, hcT, hpath, hHT, h4col, h4full⟩ :=
    five_cycle_double_fixed_palette_pairs G Y T a b Q s5 f
      haT hbT hab hQ2 hQT hs5_inj hs5_ran hσ_adj hf_exact hnoQ hno3
  let H : Finset (Fin G.n) := (Y ∪ T).filter (fun x => f x ≠ f a ∧ f x ≠ c)
  have hs5_H : ∀ i : Fin 5, s5 i ∈ H := fun i =>
    (Finset.mem_inter.mp ((hHT (s5 i)).mpr ⟨i, rfl⟩)).1
  -- Apply Martinsson-Steiner to get a rooted `K_4`-model in `H`.
  obtain ⟨M4, hM4_H, hM4_root⟩ :=
    lit.martinsson_steiner H s5 hs5_inj hs5_H hσ_adj h4col h4full
  -- Extract clean crossing pair `(C1, C2)` inside `H`.
  obtain ⟨i1, i2, i3, i4, hnd4, hna12, hna34, C1, C2, hC1H, hC2H, hC12disj, hC1S, hC2S, hC1conn, hC2conn⟩ :=
    PaperFour.FiveCycleRootedModelCleanCrossing.five_cycle_rooted_model_clean_crossing
      G H s5 hs5_inj hs5_H hσ_adj M4 hM4_H hM4_root
  -- Build the 3rd carrier `C0` for `p = (p.1, p.2)` from `hpath`.
  let P0 : Fin G.n → Prop := fun z => z ∈ Y ∪ T ∧ (f z = f a ∨ f z = c)
  let C0 : Finset (Fin G.n) := (Y ∪ T).filter (fun x => Within G.graph P0 a x)
  have hC0_mem (x : Fin G.n) : x ∈ C0 ↔ Within G.graph P0 a x := by
    simp only [C0, Finset.mem_filter]
    exact ⟨fun hx => hx.2, fun hw => ⟨hw.finish.1, hw⟩⟩
  have hC0_sub : C0 ⊆ Y ∪ T := Finset.filter_subset _ _
  have haC0 : a ∈ C0 := (hC0_mem a).mpr (.refl ⟨Finset.mem_union_right _ haT, Or.inl rfl⟩)
  have hbC0 : b ∈ C0 := (hC0_mem b).mpr hpath
  have hC0_disjH : Disjoint C0 H := by
    rw [Finset.disjoint_left]
    intro x hx0 hxH
    have hP0 := ((hC0_mem x).mp hx0).finish.2
    have hH' := (Finset.mem_filter.mp hxH).2
    rcases hP0 with h1 | h2
    · exact hH'.1 h1
    · exact hH'.2 h2
  have hC0_T : C0 ∩ T = {a, b} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx0, hxT⟩
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr hxb
        · obtain ⟨j, hj⟩ := (hs5_ran x).mp (Finset.mem_sdiff.mpr ⟨hxT, by simp [hxa, hxb]⟩)
          exact (Finset.disjoint_left.mp hC0_disjH hx0 (hj ▸ hs5_H j)).elim
    · rintro (rfl | rfl)
      · exact ⟨haC0, haT⟩
      · exact ⟨hbC0, hbT⟩
  have hC0_conn : ∀ u ∈ C0, ∀ v ∈ C0, Within G.graph (fun z => z ∈ C0) u v := by
    have lift : ∀ {v : Fin G.n}, Within G.graph P0 a v → Within G.graph (fun z => z ∈ C0) a v := by
      intro v hw
      induction hw with
      | refl hp => exact .refl ((hC0_mem _).mpr (.refl hp))
      | step q adj hz ih => exact .step ih adj ((hC0_mem _).mpr (.step q adj hz))
    intro u hu v hv
    exact (lift ((hC0_mem u).mp hu)).reverse.trans (lift ((hC0_mem v).mp hv))
  -- Identify `C1 ∩ T` and `C2 ∩ T`.
  have hHT_eq : H ∩ T = (univ : Finset (Fin 5)).image s5 := by
    ext x; rw [hHT x]; simp
  have hC1_subYT : C1 ⊆ Y ∪ T := hC1H.trans (Finset.filter_subset _ _)
  have hC2_subYT : C2 ⊆ Y ∪ T := hC2H.trans (Finset.filter_subset _ _)
  have hC1_T : C1 ∩ T = {s5 i1, s5 i2} := by
    have : C1 ∩ T = C1 ∩ (H ∩ T) := by
      ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hC1H h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [this, hHT_eq, hC1S]
  have hC2_T : C2 ∩ T = {s5 i3, s5 i4} := by
    have : C2 ∩ T = C2 ∩ (H ∩ T) := by
      ext x; simp only [Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hC2H h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [this, hHT_eq, hC2S]
  -- Normalize the two crossing pairs into ordered edges `e1, e2 ∈ E`.
  let ordPair : Fin 7 → Fin 7 → Fin 7 × Fin 7 := fun u v => if u < v then (u, v) else (v, u)
  let e1 := ordPair (σ i1) (σ i2)
  let e2 := ordPair (σ i3) (σ i4)
  have hnd4' : (i1 ≠ i2 ∧ i1 ≠ i3 ∧ i1 ≠ i4) ∧ (i2 ≠ i3 ∧ i2 ≠ i4) ∧ i3 ≠ i4 := by
    simpa [List.nodup_cons, and_assoc, and_left_comm, and_comm] using hnd4
  have ordProps : ∀ (u v : Fin 5), u ≠ v → ¬ G.graph.Adj (s5 u) (s5 v) →
      let e := ordPair (σ u) (σ v)
      e ∈ E ∧ ({s e.1, s e.2} : Finset (Fin G.n)) = {s5 u, s5 v} ∧
      (e.1 = σ u ∧ e.2 = σ v ∨ e.1 = σ v ∧ e.2 = σ u) := by
    intro u v huv hna
    have hne : σ u ≠ σ v := fun he => huv (hσ_inj he)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have heq : ordPair (σ u) (σ v) = (σ u, σ v) := by
        dsimp only [ordPair]; rw [ite_eq_left hlt]
      refine ⟨?_, ?_, ?_⟩
      · rw [heq]; exact (hE _ _).mpr ⟨hlt, hna⟩
      · rw [heq]
      · rw [heq]; exact Or.inl ⟨rfl, rfl⟩
    · have hnl : ¬ σ u < σ v := not_lt.mpr (le_of_lt hgt)
      have heq : ordPair (σ u) (σ v) = (σ v, σ u) := by
        dsimp only [ordPair]; rw [ite_eq_right hnl]
      refine ⟨?_, ?_, ?_⟩
      · rw [heq]; exact (hE _ _).mpr ⟨hgt, fun hadj => hna hadj.symm⟩
      · rw [heq]; exact Finset.pair_comm (s (σ v)) (s (σ u))
      · rw [heq]; exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨he1E, he1_eq, he1_cases⟩ := ordProps i1 i2 hnd4'.1.1 hna12
  obtain ⟨he2E, he2_eq, he2_cases⟩ := ordProps i3 i4 hnd4'.2.2 hna34
  have hnd6 : [p.1, p.2, e1.1, e1.2, e2.1, e2.2].Nodup := by
    have hpσ : ∀ j : Fin 5, σ j ≠ p.1 ∧ σ j ≠ p.2 := fun j => (hσ_ran (σ j)).mpr ⟨j, rfl⟩
    have hσne : ∀ u v : Fin 5, u ≠ v → σ u ≠ σ v := fun u v huv he => huv (hσ_inj he)
    have h12' := hσne i1 i2 hnd4'.1.1
    have h13' := hσne i1 i3 hnd4'.1.2.1
    have h14' := hσne i1 i4 hnd4'.1.2.2
    have h23' := hσne i2 i3 hnd4'.2.1.1
    have h24' := hσne i2 i4 hnd4'.2.1.2
    have h34' := hσne i3 i4 hnd4'.2.2
    rcases he1_cases with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases he2_cases with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
      rw [h1a, h1b, h2a, h2b]
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      exact ⟨⟨ne_of_lt hplt, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm⟩,
        ⟨(hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm⟩,
        ⟨h12', h13', h14'⟩, ⟨h23', h24'⟩, h34'⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      exact ⟨⟨ne_of_lt hplt, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm⟩,
        ⟨(hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm⟩,
        ⟨h12', h14', h13'⟩, ⟨h24', h23'⟩, h34'.symm⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      exact ⟨⟨ne_of_lt hplt, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm⟩,
        ⟨(hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm⟩,
        ⟨h12'.symm, h23', h24'⟩, ⟨h13', h14'⟩, h34'⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      exact ⟨⟨ne_of_lt hplt, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm, (hpσ _).1.symm⟩,
        ⟨(hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm, (hpσ _).2.symm⟩,
        ⟨h12'.symm, h24', h23'⟩, ⟨h14', h13'⟩, h34'.symm⟩
  have hmS : ({p, e1, e2} : Finset (Fin 7 × Fin 7)) ∈ S :=
    htriple_in_S p hpE e1 he1E e2 he2E hnd6
  have hpe1 : p ≠ e1 := by intro he; rw [he] at hnd6; simp [List.nodup_cons] at hnd6
  have hpe2 : p ≠ e2 := by intro he; rw [he] at hnd6; simp [List.nodup_cons] at hnd6
  have he12 : e1 ≠ e2 := by intro he; rw [he] at hnd6; simp [List.nodup_cons] at hnd6
  apply hnoY {p, e1, e2} hmS
  let L : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun e => if e = p then C0 else if e = e1 then C1 else C2
  refine ⟨L, ?_, ?_⟩
  · intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp only [L, ↓reduceIte]
      exact ⟨hC0_sub, hC0_T, hC0_conn⟩
    · simp only [L, hpe1.symm, ↓reduceIte]
      exact ⟨hC1_subYT, hC1_T.trans he1_eq.symm, hC1conn⟩
    · simp only [L, hpe2.symm, he12.symm, ↓reduceIte]
      exact ⟨hC2_subYT, hC2_T.trans he2_eq.symm, hC2conn⟩
  · intro e he f' hf' hef
    simp only [mem_insert, mem_singleton] at he hf'
    rcases he with rfl | rfl | rfl <;> rcases hf' with rfl | rfl | rfl
    · exact (hef rfl).elim
    · simp only [L, ↓reduceIte, hpe1.symm]
      exact Finset.disjoint_of_subset_right hC1H hC0_disjH
    · simp only [L, ↓reduceIte, hpe2.symm, he12.symm]
      exact Finset.disjoint_of_subset_right hC2H hC0_disjH
    · simp only [L, ↓reduceIte, hpe1.symm]
      exact (Finset.disjoint_of_subset_right hC1H hC0_disjH).symm
    · exact (hef rfl).elim
    · simp only [L, ↓reduceIte, hpe1.symm, hpe2.symm, he12.symm]
      exact hC12disj
    · simp only [L, ↓reduceIte, hpe2.symm, he12.symm]
      exact (Finset.disjoint_of_subset_right hC2H hC0_disjH).symm
    · simp only [L, ↓reduceIte, hpe1.symm, hpe2.symm, he12.symm]
      exact hC12disj.symm
    · exact (hef rfl).elim

theorem close_h4 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) :=
    PaperFour.DenseLiterature.edge_list_ordered_iff E (by decide) hM
  obtain ⟨⟨w, hw_ne, hzip, hentries, hcover⟩, homit⟩ :=
    PaperFour.HfourExchangeWalkAndOmissions.hfour_exchange_walk_and_omissions E rfl
  -- All disjoint pairs in `E` link on both `A` and `B`.
  have hpair_rule := PaperFour.DenseLiterature.dense_omitted_pair_rule h lit.route s hs hrange
  have hlink_all : ∀ U ∈ [A, B], ∀ q ∈ E, ∀ e ∈ E, [q.1, q.2, e.1, e.2].Nodup →
      ∃ P Q : Finset (Fin G.n), Disjoint P Q ∧ s q.1 ∈ P ∧ s q.2 ∈ P ∧ s e.1 ∈ Q ∧ s e.2 ∈ Q ∧
        P ⊆ insert (s q.1) (insert (s q.2) U) ∧ Q ⊆ insert (s e.1) (insert (s e.2) U) ∧
        (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
        (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v) := by
    intro U hU q hq e he hnd
    by_contra hnp
    obtain ⟨i, j, k, hnd7, hijE, u, hu, hkuE⟩ := homit q hq e he hnd
    have hnij : ¬ G.graph.Adj (s i) (s j) := ((hE i j).mp hijE).2
    have hku_adj : G.graph.Adj (s k) (s u) :=
      (hpair_rule U hU q.1 q.2 e.1 e.2 i j k hnd7 hnp hnij).1 u hu
    rcases hkuE with h1 | h2
    · exact ((hE k u).mp h1).2 hku_adj
    · exact ((hE u k).mp h2).2 hku_adj.symm
  have hdecode :=
    (PaperFour.CutExchangeDecode.cut_exchange_decode G s E w hE hw_ne hzip hentries hcover).2.1
  let S := (w.map List.toFinset).toFinset
  have hdoubles : ∀ m ∈ S, ∀ q ⊆ m, q.card = 2 →
      (∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ q, L e ⊆ A ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
          (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧
        (∀ e ∈ q, ∀ p ∈ q, e ≠ p → Disjoint (L e) (L p))) ∧
      (∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ q, L e ⊆ B ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
          (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧
        (∀ e ∈ q, ∀ p ∈ q, e ≠ p → Disjoint (L e) (L p))) := by
    intro m hm q hqm hq2
    obtain ⟨_, hedge, hmdisj⟩ := (hdecode m).mp hm
    obtain ⟨e1, e2, he12, rfl⟩ := Finset.card_eq_two.mp hq2
    have he1m : e1 ∈ m := hqm (by simp)
    have he2m : e2 ∈ m := hqm (by simp)
    have he1E : e1 ∈ E := (hE e1.1 e1.2).mpr (hedge e1 he1m)
    have he2E : e2 ∈ E := (hE e2.1 e2.2).mpr (hedge e2 he2m)
    have hdis := Finset.disjoint_left.mp (hmdisj e1 he1m e2 he2m he12)
    have hnd4 : [e1.1, e1.2, e2.1, e2.2].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
        not_or, not_false_eq_true, or_false, and_true]
      refine ⟨⟨ne_of_lt (hedge e1 he1m).1,
               fun h => hdis (a := e1.1) (by simp) (by simp [h]), fun h => hdis (a := e1.1) (by simp) (by simp [h])⟩,
              ⟨fun h => hdis (a := e1.2) (by simp) (by simp [h]), fun h => hdis (a := e1.2) (by simp) (by simp [h])⟩,
              ne_of_lt (hedge e2 he2m).1⟩
    have mkOne : ∀ (U : Finset (Fin G.n)), U ∈ [A, B] → Disjoint U T →
        ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
          (∀ e ∈ ({e1, e2} : Finset _), L e ⊆ U ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
            (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧
          (∀ e ∈ ({e1, e2} : Finset _), ∀ p ∈ ({e1, e2} : Finset _), e ≠ p → Disjoint (L e) (L p)) := by
      intro U hU hUT
      obtain ⟨P, Q, hPQ, hp1, hp2, hq1, hq2', hPsub, hQsub, hPc, hQc⟩ :=
        hlink_all U hU e1 he1E e2 he2E hnd4
      have hPcar := (PaperFour.DenseLiterature.carrier_iff_insert hUT
        ((hrange _).mpr ⟨e1.1, rfl⟩) ((hrange _).mpr ⟨e1.2, rfl⟩)).mpr ⟨hp1, hp2, hPsub⟩
      have hQcar := (PaperFour.DenseLiterature.carrier_iff_insert hUT
        ((hrange _).mpr ⟨e2.1, rfl⟩) ((hrange _).mpr ⟨e2.2, rfl⟩)).mpr ⟨hq1, hq2', hQsub⟩
      let L : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun e => if e = e1 then P else Q
      refine ⟨L, ?_, ?_⟩
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · simp only [L, ↓reduceIte]; exact ⟨hPcar.1, hPcar.2, hPc⟩
        · simp only [L, he12.symm, ↓reduceIte]; exact ⟨hQcar.1, hQcar.2, hQc⟩
      · intro e he p hp hep
        simp only [mem_insert, mem_singleton] at he hp
        rcases he with rfl | rfl <;> rcases hp with rfl | rfl
        · exact (hep rfl).elim
        · simp only [L, ↓reduceIte, he12.symm]; exact hPQ
        · simp only [L, ↓reduceIte, he12.symm]; exact hPQ.symm
        · exact (hep rfl).elim
    exact ⟨mkOne A (by simp) h.disjointA, mkOne B (by simp) h.disjointB⟩
  have hside : ∀ U ∈ [A, B],
      (∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) ∧
      (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u) := by
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hUA | hUB
    · rw [hUA]; exact ⟨h.connA, fun x hx => by obtain ⟨u, hu, hadj⟩ := h.hitA x hx; exact ⟨u, hu, hadj.symm⟩⟩
    · rw [hUB]; exact ⟨h.connB, fun x hx => by obtain ⟨u, hu, hadj⟩ := h.hitB x hx; exact ⟨u, hu, hadj.symm⟩⟩
  obtain ⟨hno, X, Y, hXY, hownsX, hownsY⟩ :=
    PaperFour.ExchangeOwnershipFromExtendibleDoubleLinks.exchange_ownership_from_extendible_double_links
      G A B T s E w h.crit h.sep h.part h.card hs hrange hside h.ind hE
      hw_ne hzip hentries hcover hdoubles
  rcases hXY with ⟨hXA, hYB⟩ | ⟨hXB, hYA⟩
  · rw [hXA] at hownsX hownsY
    rw [hYB] at hownsY
    exact h4_close_oriented h lit s hs hrange w hE hw_ne hzip hentries hcover homit
      (hlink_all B (by simp)) (fun m hm => (hno m hm).2) hownsX hownsY
  · rw [hXB] at hownsX hownsY
    rw [hYA] at hownsY
    exact h4_close_oriented h.swap lit s hs hrange w hE hw_ne hzip hentries hcover homit
      (hlink_all A (by simp)) (fun m hm => (hno m hm).1) hownsX hownsY

#print axioms close_cd1
#print axioms close_cd2
#print axioms close_cd3
#print axioms close_h5
#print axioms close_h6
#print axioms close_h4
end PaperFour.DenseCloseCDH
