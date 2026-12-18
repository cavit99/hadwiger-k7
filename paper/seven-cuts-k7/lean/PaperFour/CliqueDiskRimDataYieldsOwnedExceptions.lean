import PaperFour.SideExceptions
import PaperFour.RecipientBudget
import PaperFour.UncliquedDegreeSevenNeighbourBoundsCriticalSix
import PaperFour.CriticalSixNeighbourhoodStableBudget
import PaperFour.RotationExceptionCliqueDegreeOwnership

namespace PaperFour.CliqueDiskRimDataYieldsOwnedExceptions
open C21 C21.Graph Finset
open scoped Classical
private theorem rim_mem_neighbours (G : Graph) (v w : Fin G.n) :
    w ∈ G.neighbours v ↔ G.graph.Adj v w := by
  first
  | rfl
  | (simp [C21.Graph.neighbours, C21.Graph.graph] <;> done)
  | exact?

private theorem rim_mem_boundary (G : Graph) (A : Finset (Fin G.n)) (w : Fin G.n) :
    w ∈ G.boundary A ↔ w ∉ A ∧ ∃ v ∈ A, G.graph.Adj v w := by
  first
  | (simp [C21.Graph.boundary, rim_mem_neighbours, and_comm] <;> done)
  | (simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph, and_comm] <;> done)
  | exact?

private theorem rim_degree_card (G : Graph) (v : Fin G.n) :
    G.deg v = (G.neighbours v).card := by
  first
  | rfl
  | exact?

private theorem rim_min_degree (G : Graph) (hconn : KConnected 7 G) (v : Fin G.n) :
    7 ≤ G.deg v := by
  classical
  by_contra! hv
  have hb : ∃ b : Fin G.n, b ∉ insert v (G.neighbours v) := by
    by_contra! hall
    have hs : (Finset.univ : Finset (Fin G.n)) ⊆ insert v (G.neighbours v) :=
      fun b _ => hall b
    have hc := Finset.card_le_card hs
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    have hi : (insert v (G.neighbours v)).card ≤ G.deg v + 1 := by
      rw [rim_degree_card]
      by_cases h : v ∈ G.neighbours v
      · simp [h]
      · simp [Finset.card_insert_of_notMem h]
    have hn := hconn.1
    omega
  obtain ⟨b, hb⟩ := hb
  have hsep : G.Separated {v} {b} := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxv hxb
      have h₁ : x = v := Finset.mem_singleton.mp hxv
      have h₂ : x = b := Finset.mem_singleton.mp hxb
      exact hb (Finset.mem_insert.mpr (Or.inl (h₂.symm.trans h₁)))
    · intro x hx y hy hxy
      have h₁ : x = v := Finset.mem_singleton.mp hx
      have h₂ : y = b := Finset.mem_singleton.mp hy
      rw [h₁, h₂] at hxy
      exact hb (Finset.mem_insert.mpr (Or.inr ((rim_mem_neighbours G v b).mpr hxy)))
  have hsub : G.boundary {v} ⊆ G.neighbours v := by
    intro x hx
    obtain ⟨_, a, ha, hax⟩ := (rim_mem_boundary G {v} x).mp hx
    have h : a = v := Finset.mem_singleton.mp ha
    rw [h] at hax
    exact (rim_mem_neighbours G v x).mpr hax
  have hc := hconn.2 {v} {b} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _) hsep
  have hs := Finset.card_le_card hsub
  rw [← rim_degree_card] at hs
  omega

private theorem rim_uncliqued_bounds (G : Graph) (z v : Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hd : G.deg z = 7)
    (hno : ¬ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧
      (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b))
    (hv : v ∈ G.neighbours z) :
    8 ≤ G.deg v ∧ (4 ≤ (G.neighbours z ∩ G.neighbours v).card → 9 ≤ G.deg v) := by
  classical
  have he := (rim_mem_neighbours G z v).mp hv
  have hzv := (rim_mem_neighbours G v z).mpr he.symm
  have hb :=
    PaperFour.UncliquedDegreeSevenNeighbourBoundsCriticalSix.uncliqued_degree_seven_neighbour_bounds_critical_six
      G z hcrit hd (fun K hK hz hcl => hno ⟨K, hK, hz, hcl⟩) v he
  refine ⟨?_, hb.2⟩
  have hmin : 7 ≤ G.deg v := by
    by_contra! hlt
    have h5 : 5 ≤ G.deg v := by
      simpa using
        (PaperFour.CriticalSixNeighbourhoodStableBudget.critical_six_neighbourhood_stable_budget
          G v ∅ hcrit (by simp) (by intro a ha; simp at ha))
    have hcl (a : Fin G.n) (ha : a ∈ G.neighbours v)
        (b : Fin G.n) (hbm : b ∈ G.neighbours v) (hab : a ≠ b) :
        G.graph.Adj a b := by
      by_contra hn
      let P : Finset (Fin G.n) := {a, b}
      have hP : P ⊆ G.neighbours v := by
        intro x hx
        change x ∈ insert a {b} at hx
        rcases Finset.mem_insert.mp hx with h | h
        · rwa [h]
        · rwa [Finset.mem_singleton.mp h]
      have hPi : G.graph.IsIndepSet ↑P := by
        intro x hx y hy hxy
        change x ∈ insert a ({b} : Finset (Fin G.n)) at hx
        change y ∈ insert a ({b} : Finset (Fin G.n)) at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> subst x <;> subst y
        · exact (hxy rfl).elim
        · exact hn
        · exact fun h => hn h.symm
        · exact (hxy rfl).elim
      have hPc : P.card = 2 := by simp [P, hab]
      have h := PaperFour.CriticalSixNeighbourhoodStableBudget.critical_six_neighbourhood_stable_budget
        G v P hcrit hP hPi
      omega
    have hs : (G.neighbours v).erase z ⊆ G.neighbours z ∩ G.neighbours v := by
      intro a ha
      obtain ⟨hne, hav⟩ := Finset.mem_erase.mp ha
      exact Finset.mem_inter.mpr
        ⟨(rim_mem_neighbours G z a).mpr (hcl z hzv a hav hne.symm), hav⟩
    have hc := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hzv, ← rim_degree_card G v] at hc
    have h9 := hb.2 (by omega)
    omega
  have hne := hb.1
  omega

theorem clique_disk_rim_data_yields_owned_exceptions : ∀ (G : Graph) (E L C W F : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → L ⊆ E → Disjoint E W → Disjoint C W → G.boundary E = C ∪ W → W.card = 4 → (∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.graph.Adj x y) → F ⊆ W → F.card = 2 → (∀ x ∈ E \ L, ∀ y ∈ F, ¬ G.graph.Adj x y) → let I := E \ L; let p := fun x => ((E ∪ C) ∩ G.neighbours x).card; let k := ∑ x ∈ C, (E ∩ G.neighbours x).card; 6 ≤ k → 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6 * I.card + 4 * L.card + 8 → (∀ z ∈ I, p z = 5 → ∃ q : Fin 5 → Fin G.n, Function.Injective q ∧ (∀ i, q i ∈ (E ∪ C) ∩ G.neighbours z) ∧ (∀ i j, G.graph.Adj (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i)) → (∀ X : Finset (Fin G.n), X.card = 3 → (∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.graph.Adj a b) → ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) → ∃ J ⊆ E, 3 ≤ J.card ∧ (∀ z ∈ J, G.deg z = 7 ∧ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) ∧ (∀ v ∈ K, v ∉ W → G.deg v = 7 → v = z)) := by
  classical
  intro G E L C W F hcrit hconn hLE hEW hCW hbnd hW4 hWcl hFW hF2 hIF
    I p k hk6 heuler hrot htri
  have hIL_eq : I ∪ L = E := by
    ext x
    simp only [I, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxE, _⟩ | hxL)
      · exact hxE
      · exact hLE hxL
    · intro hxE
      by_cases hxL : x ∈ L
      · exact Or.inr hxL
      · exact Or.inl ⟨hxE, hxL⟩
  have hECW : Disjoint (E ∪ C) W := Finset.disjoint_union_left.mpr ⟨hEW, hCW⟩
  have hWF_card : (W \ F).card = 2 := by
    have h := Finset.card_sdiff_add_card_inter W F
    rw [Finset.inter_eq_right.mpr hFW, hW4, hF2] at h
    omega
  have hdeg_le : ∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card := by
    intro v hv
    have hvE : v ∈ E := hIL_eq ▸ hv
    have hsub : G.neighbours v ⊆ ((E ∪ C) ∩ G.neighbours v) ∪ (W ∩ G.neighbours v) := by
      intro u hu
      by_cases huE : u ∈ E
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ huE, hu⟩)
      · have hub : u ∈ G.boundary E :=
          (rim_mem_boundary G E u).mpr ⟨huE, v, hvE, (rim_mem_neighbours G v u).mp hu⟩
        rw [hbnd] at hub
        rcases Finset.mem_union.mp hub with huC | huW
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ huC, hu⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨huW, hu⟩)
    calc
      G.deg v = (G.neighbours v).card := rim_degree_card G v
      _ ≤ (((E ∪ C) ∩ G.neighbours v) ∪ (W ∩ G.neighbours v)).card := Finset.card_le_card hsub
      _ ≤ p v + (W ∩ G.neighbours v).card := Finset.card_union_le _ _
  have hint_prop : ∀ z ∈ I, p z = 5 →
      G.deg z = 7 ∧ W \ F ⊆ G.neighbours z ∧
      (∀ x, x ∈ G.neighbours z ↔ x ∈ W \ F ∨ x ∈ (E ∪ C) ∩ G.neighbours z) := by
    intro z hzI hpz
    have h7 : 7 ≤ G.deg z := rim_min_degree G hconn z
    have hle : G.deg z ≤ 5 + (W ∩ G.neighbours z).card := by
      simpa [hpz] using hdeg_le z (Finset.mem_union_left _ hzI)
    have hsubWF : W ∩ G.neighbours z ⊆ W \ F := by
      intro x hx
      obtain ⟨hxW, hxz⟩ := Finset.mem_inter.mp hx
      refine Finset.mem_sdiff.mpr ⟨hxW, fun hxF => ?_⟩
      exact hIF z hzI x hxF ((rim_mem_neighbours G z x).mp hxz)
    have hcard_le : (W ∩ G.neighbours z).card ≤ 2 := by
      have := Finset.card_le_card hsubWF
      omega
    have hdz : G.deg z = 7 := by omega
    have hcard_eq : (W \ F).card ≤ (W ∩ G.neighbours z).card := by omega
    have heqWF : W ∩ G.neighbours z = W \ F :=
      Finset.eq_of_subset_of_card_le hsubWF hcard_eq
    have hWF_sub : W \ F ⊆ G.neighbours z := by
      rw [← heqWF]
      exact Finset.inter_subset_right
    refine ⟨hdz, hWF_sub, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · by_cases hxE : x ∈ E
      · exact Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxE, hx⟩)
      · have hzE : z ∈ E := (Finset.mem_sdiff.mp hzI).1
        have hxb : x ∈ G.boundary E :=
          (rim_mem_boundary G E x).mpr ⟨hxE, z, hzE, (rim_mem_neighbours G z x).mp hx⟩
        rw [hbnd] at hxb
        rcases Finset.mem_union.mp hxb with hxC | hxW
        · exact Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hxC, hx⟩)
        · exact Or.inl (heqWF ▸ Finset.mem_inter.mpr ⟨hxW, hx⟩)
    · rcases hx with hxWF | hxEC
      · exact hWF_sub hxWF
      · exact (Finset.mem_inter.mp hxEC).2
  let Z : Finset (Fin G.n) :=
    (I.filter (fun x => p x = 5)).filter
      (fun z => ¬ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b))
  have hZ_sub_filt : Z ⊆ I.filter (fun x => p x = 5) := Finset.filter_subset _ _
  have hZ_sub_E : Z ⊆ E := by
    intro z hz
    have hz1 := Finset.mem_filter.mp (hZ_sub_filt hz)
    exact (Finset.mem_sdiff.mp hz1.1).1
  have hZ_recip : (∑ t ∈ C, (Z ∩ G.neighbours t).card) ≤ k := by
    simpa [k] using PaperFour.RecipientBudget.recipient_budget G E C Z hZ_sub_E
  have hZ_deg5 : ∀ z ∈ Z, 5 ≤ ((I ∪ L ∪ C) ∩ G.neighbours z).card := by
    intro z hz
    have hz1 := Finset.mem_filter.mp (hZ_sub_filt hz)
    have hpz : p z = 5 := hz1.2
    rw [hIL_eq]
    exact hpz.ge
  have hZ_adj : ∀ z ∈ Z, ∀ v ∈ I ∪ L, G.graph.Adj z v →
      8 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v) := by
    intro z hz v hv hzv
    have hz_mem := Finset.mem_filter.mp hz
    have hz_filt := Finset.mem_filter.mp hz_mem.1
    have hzI : z ∈ I := hz_filt.1
    have hpz : p z = 5 := hz_filt.2
    have hno : ¬ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) := hz_mem.2
    obtain ⟨hdz, hWF_sub_z, _⟩ := hint_prop z hzI hpz
    have hbd := rim_uncliqued_bounds G z v hcrit hdz hno ((rim_mem_neighbours G z v).mpr hzv)
    refine ⟨hbd.1, fun hWF_sub_v => hbd.2 ?_⟩
    obtain ⟨q, hqinj, hqmem, hqadj⟩ := hrot z hzI hpz
    have himg : Finset.univ.image q = (E ∪ C) ∩ G.neighbours z := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hqmem i
      · rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
        exact hpz.le
    have hvE : v ∈ E := hIL_eq ▸ hv
    have hvEC : v ∈ (E ∪ C) ∩ G.neighbours z :=
      Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvE, (rim_mem_neighbours G z v).mpr hzv⟩
    rw [← himg] at hvEC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvEC
    let a := q (i - 1)
    let b := q (i + 1)
    have hne_idx : i - 1 ≠ i + 1 := by
      fin_cases i <;> decide
    have hab : a ≠ b := fun h => hne_idx (hqinj h)
    have ha_mem : a ∈ G.neighbours z ∩ G.neighbours (q i) := by
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hqmem (i - 1))).2, ?_⟩
      exact (rim_mem_neighbours G (q i) a).mpr ((hqadj i (i - 1)).mpr (Or.inr (sub_add_cancel i 1)))
    have hb_mem : b ∈ G.neighbours z ∩ G.neighbours (q i) := by
      refine Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hqmem (i + 1))).2, ?_⟩
      exact (rim_mem_neighbours G (q i) b).mpr ((hqadj i (i + 1)).mpr (Or.inl rfl))
    have ha_notW : a ∉ W \ F := fun h =>
      Finset.disjoint_left.mp hECW (Finset.mem_inter.mp (hqmem (i - 1))).1 (Finset.mem_sdiff.mp h).1
    have hb_notW : b ∉ W \ F := fun h =>
      Finset.disjoint_left.mp hECW (Finset.mem_inter.mp (hqmem (i + 1))).1 (Finset.mem_sdiff.mp h).1
    let S : Finset (Fin G.n) := (W \ F) ∪ ({a, b} : Finset (Fin G.n))
    have hS_sub : S ⊆ G.neighbours z ∩ G.neighbours (q i) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxWF | hxab
      · exact Finset.mem_inter.mpr ⟨hWF_sub_z hxWF, hWF_sub_v hxWF⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
        rcases hxab with rfl | rfl
        · exact ha_mem
        · exact hb_mem
    have hdisj : Disjoint (W \ F) ({a, b} : Finset (Fin G.n)) := by
      rw [Finset.disjoint_left]
      intro x hxWF hxab
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab
      rcases hxab with rfl | rfl
      · exact ha_notW hxWF
      · exact hb_notW hxWF
    have hS_card : S.card = 4 := by
      rw [Finset.card_union_of_disjoint hdisj, hWF_card]
      have : ({a, b} : Finset (Fin G.n)).card = 2 := by
        simp [hab]
      omega
    have hle_card := Finset.card_le_card hS_sub
    omega
  have hside := PaperFour.SideExceptions.side_exceptions G I L C W F Z p k
    hW4 hFW hF2 hIF
    (fun v _ => rim_min_degree G hconn v)
    hdeg_le hk6 heuler hZ_sub_filt hZ_deg5 hZ_recip hZ_adj
    (fun v S hS hSi =>
      PaperFour.CriticalSixNeighbourhoodStableBudget.critical_six_neighbourhood_stable_budget
        G v S hcrit hS hSi)
    (Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2)
  dsimp only at hside
  refine ⟨((I.filter (fun x => p x = 5)) \ Z) ∪ (L.filter (fun x => p x = 3)), ?_, hside.1, ?_⟩
  · exact hIL_eq ▸ hside.2
  · intro z hzJ
    rcases Finset.mem_union.mp hzJ with hzI_mem | hzL_mem
    · obtain ⟨hz_filt, hz_notZ⟩ := Finset.mem_sdiff.mp hzI_mem
      obtain ⟨hzI, hpz⟩ := Finset.mem_filter.mp hz_filt
      have hK_ex : ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧
          (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) := by
        by_contra hno
        exact hz_notZ (Finset.mem_filter.mpr ⟨hz_filt, hno⟩)
      obtain ⟨K, hK5, hzK, hKcl⟩ := hK_ex
      obtain ⟨hdz, hWF_sub, hznei⟩ := hint_prop z hzI hpz
      obtain ⟨q, hqinj, hqmem, hqadj⟩ := hrot z hzI hpz
      have himg : Finset.univ.image q = (E ∪ C) ∩ G.neighbours z := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hqmem i
        · rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
          exact hpz.le
      have hqnotD : ∀ i, q i ∉ W \ F := fun i h =>
        Finset.disjoint_left.mp hECW (Finset.mem_inter.mp (hqmem i)).1 (Finset.mem_sdiff.mp h).1
      have hznei' : ∀ x, x ∈ G.neighbours z ↔ x ∈ W \ F ∨ ∃ i, q i = x := by
        intro x
        rw [hznei x, ← himg]
        simp [Finset.mem_image]
      have hown :=
        PaperFour.RotationExceptionCliqueDegreeOwnership.rotation_exception_clique_degree_ownership
          G z (W \ F) K q hcrit hdz hWF_card hqinj hqnotD hznei' hqadj htri hK5 hzK hKcl
      refine ⟨hdz, K, hK5, hzK, hKcl, fun v hvK hvW hdv => ?_⟩
      exact hown.2 v hvK (fun hvD => hvW (Finset.mem_sdiff.mp hvD).1) hdv
    · obtain ⟨hzL, hpz⟩ := Finset.mem_filter.mp hzL_mem
      have h7 : 7 ≤ G.deg z := rim_min_degree G hconn z
      have hle : G.deg z ≤ 3 + (W ∩ G.neighbours z).card := by
        simpa [hpz] using hdeg_le z (Finset.mem_union_right _ hzL)
      have hcard_le : (W ∩ G.neighbours z).card ≤ 4 := by
        have := Finset.card_le_card (Finset.inter_subset_left : W ∩ G.neighbours z ⊆ W)
        omega
      have hdz : G.deg z = 7 := by omega
      have hWeq : W ∩ G.neighbours z = W :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hWsub : W ⊆ G.neighbours z := by
        rw [← hWeq]
        exact Finset.inter_subset_right
      have hznotW : z ∉ W := Finset.disjoint_left.mp hEW (hLE hzL)
      refine ⟨hdz, insert z W, ?_, Finset.mem_insert_self z W, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hznotW, hW4]
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haW <;>
          rcases Finset.mem_insert.mp hb with rfl | hbW
        · exact (hab rfl).elim
        · exact (rim_mem_neighbours G a b).mp (hWsub hbW)
        · exact ((rim_mem_neighbours G b a).mp (hWsub haW)).symm
        · exact hWcl a haW b hbW hab
      · intro v hv hvW _
        rcases Finset.mem_insert.mp hv with rfl | hvW'
        · rfl
        · exact (hvW hvW').elim

end PaperFour.CliqueDiskRimDataYieldsOwnedExceptions

#print axioms PaperFour.CliqueDiskRimDataYieldsOwnedExceptions.clique_disk_rim_data_yields_owned_exceptions
