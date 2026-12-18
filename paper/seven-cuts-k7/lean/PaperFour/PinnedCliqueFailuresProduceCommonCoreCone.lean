import PaperFour.CriticalSixCliqueFailuresPinnedTransport
import PaperFour.ThreeRootPastingHostConnectivity
import PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin
import PaperFour.TriangleCoreCollectsFailedPinContactsInOneFace

namespace PaperFour.PinnedCliqueFailuresProduceCommonCoreCone
open C21 C21.Graph Finset
open scoped Classical
theorem pinned_clique_failures_produce_common_core_cone : ∀ (G : Graph) (A B T W F : Finset (Fin G.n)) (r : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → PaperFour.Cut G T → G.Separated A B → B.Nonempty → 2 ≤ A.card → G.boundary A = T → T.card = 7 → W.card = 4 → Function.Injective r → Disjoint W ((univ : Finset (Fin 3)).image r) → T = W ∪ (univ : Finset (Fin 3)).image r → F ⊆ W → 2 ≤ F.card → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → ¬ G.graph.Adj (r 0) (r 1) → let links := fun (E Z : Finset (Fin G.n)) (a b c x : Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ E ∪ Z ∧ Y ⊆ E ∪ Z ∧ Disjoint X Y ∧ X ∩ Z = {a,b} ∧ Y ∩ Z = {c,x} ∧ (∀ Q ∈ ([X,Y] : List (Finset (Fin G.n))), ∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z : Fin G.n => z ∈ Q) u v); (∀ x ∈ F, ¬ links A T (r 0) (r 1) (r 2) x) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v : Fin 6 => u.val < 3 ∧ 3 ≤ v.val); let planar := fun (Z : Type) (H : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let add := fun (H : SimpleGraph (Fin G.n)) (x : Fin G.n) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun u v : Fin G.n => H.Adj u v ∨ (u = x ∧ v ∈ S)); let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun u v : Option (Fin G.n) => (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ H.Adj y z) ∨ (u = none ∧ ∃ y ∈ S, v = some y)); (∀ (E : Finset (Fin G.n)) (s : Fin 4 → Fin G.n), G.Separated E B → (G.boundary E).card = 7 → Function.Injective s → let D := (univ : Finset (Fin 4)).image s; D ⊆ G.boundary E → ¬ links E (G.boundary E) (s 0) (s 2) (s 1) (s 3) → let U := E ∪ D; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n => (u ∈ U ∧ v ∈ U ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨ ∃ i : Fin 4, u = s i ∧ v = s (i + 1)); planar (Option (Fin G.n)) (cone H D)) → (∀ (V : Finset (Fin G.n)) (H : SimpleGraph (Fin G.n)), 3 < V.card → (∀ u v : Fin G.n, H.Adj u v → u ∈ V ∧ v ∈ V) → (∀ R : Finset (Fin G.n), R ⊆ V → R.card ≤ 2 → ∀ u ∈ V \ R, ∀ v ∈ V \ R, Within H (fun z : Fin G.n => z ∈ V \ R) u v) → planar (Fin G.n) H → ∃ faces : Finset (Finset (Fin G.n)), (∀ Q ∈ faces, Q ⊆ V) ∧ (∀ Q ⊆ V, Q.card = 3 → (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.Adj u v) → (∀ u ∈ V \ Q, ∀ v ∈ V \ Q, Within H (fun z : Fin G.n => z ∈ V \ Q) u v) → Q ∈ faces) ∧ (∀ u v : Fin G.n, H.Adj u v → (faces.filter (fun Q : Finset (Fin G.n) => u ∈ Q ∧ v ∈ Q)).card ≤ 2) ∧ (∀ (x : Fin G.n) (S : Finset (Fin G.n)), x ∉ V → S ⊆ V → planar (Fin G.n) (add H x S) → ∃ Q ∈ faces, S ⊆ Q) ∧ (∀ Q ∈ faces, planar (Option (Fin G.n)) (cone H Q))) → ∃ (E L : Finset (Fin G.n)) (a b c : Fin G.n), E ⊆ A ∧ 3 ≤ E.card ∧ L ⊆ E ∧ [a,b,c].Nodup ∧ (let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; Disjoint W C ∧ Disjoint E C ∧ G.boundary E = W ∪ C ∧ ¬ G.graph.Adj a b ∧ (∀ d ∈ C, 2 ≤ (E ∩ G.neighbours d).card) ∧ (∀ v ∈ E, ∀ x ∈ F, G.graph.Adj v x → v ∈ L) ∧ (let J : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n => u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))); (∀ R : Finset (Fin G.n), R ⊆ U → R.card ≤ 2 → ∀ u ∈ U \ R, ∀ v ∈ U \ R, Within J (fun z : Fin G.n => z ∈ U \ R) u v) ∧ planar (Option (Fin G.n)) (cone J (insert a (insert b L))))) := by
  intro G A B T W F r hcrit hkconn _hcut hsep hBne hAcard hbdA hTcard hWcard hrinj hWdisj hTunion hFW hFcard _hWclique hnadjr links hfail K33 planar add cone h4wheel hfaces
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hfail' : ∀ x ∈ F, ¬ (∃ X Y : Finset (Fin G.n),
      X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
        X ∩ T = {r 0, r 1} ∧ Y ∩ T = {r 2, x} ∧
        (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z : Fin G.n => z ∈ X) u v) ∧
        (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z : Fin G.n => z ∈ Y) u v)) := by
    intro x hx ⟨X, Y, hX, hY, hXY, hXT, hYT, hXc, hYc⟩
    refine hfail x hx ⟨X, Y, hX, hY, hXY, hXT, hYT, ?_⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact hXc
    · rcases List.mem_cons.mp hQ' with rfl | hQ''
      · exact hYc
      · cases hQ''
  obtain ⟨E, s, Q, hEA, hEcard, hEconn, hsinj, hWsdisj, hbdE, hQ, _hQdisj, hEneigh, hnadjs, hfailE⟩ :=
    PaperFour.CriticalSixCliqueFailuresPinnedTransport.critical_six_clique_failures_pinned_transport
      G A B T W F r hcrit hkconn hsep hBne hAcard hbdA hTcard hWcard hrinj hWdisj hTunion hFne hFW hfail'
  let a : Fin G.n := s 0
  let b : Fin G.n := s 1
  let c : Fin G.n := s 2
  let C : Finset (Fin G.n) := {a, b, c}
  let U : Finset (Fin G.n) := E ∪ C
  have hab : a ≠ b := fun h => absurd (hsinj h) (by decide)
  have hac : a ≠ c := fun h => absurd (hsinj h) (by decide)
  have hbc : b ≠ c := fun h => absurd (hsinj h) (by decide)
  have hNodup_abc : [a, b, c].Nodup := by
    simp [hab, hac, hbc]
  have hC_eq : C = (univ : Finset (Fin 3)).image s := by
    ext z
    simp only [C, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hWdisjC : Disjoint W C := by
    rw [hC_eq]
    exact hWsdisj
  have hbdSpec : ∀ v, v ∈ G.boundary E ↔ v ∉ E ∧ ∃ u ∈ E, G.graph.Adj u v := by
    intro v
    simp [C21.Graph.boundary, C21.vertexBoundary]
  have hEdisj_bd : Disjoint E (G.boundary E) := by
    rw [Finset.disjoint_left]
    intro v hvE hvbd
    exact ((hbdSpec v).mp hvbd).1 hvE
  have hbdE_eq : G.boundary E = W ∪ C := by
    rw [hbdE, hC_eq]
  have hCsub_bd : C ⊆ G.boundary E := by
    rw [hbdE_eq]
    exact Finset.subset_union_right
  have hWsub_bd : W ⊆ G.boundary E := by
    rw [hbdE_eq]
    exact Finset.subset_union_left
  have hEdisjC : Disjoint E C :=
    Finset.disjoint_of_subset_right hCsub_bd hEdisj_bd
  have hCcard : C.card = 3 := by
    simp [C, hab, hac, hbc]
  have hbdEcard : (G.boundary E).card = 7 := by
    rw [hbdE_eq, Finset.card_union_of_disjoint hWdisjC, hWcard, hCcard]
  have hEneighC : ∀ d ∈ C, 2 ≤ (E ∩ G.neighbours d).card := by
    intro d hd
    simp only [C, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hEneigh 0
    · exact hEneigh 1
    · exact hEneigh 2
  have hFdisjU : Disjoint F U := by
    refine Finset.disjoint_of_subset_left hFW ?_
    refine Finset.disjoint_union_right.mpr ⟨?_, hWdisjC⟩
    exact (Finset.disjoint_of_subset_right hWsub_bd hEdisj_bd).symm
  let J : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n =>
    u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v)))
  have hJ_iff : ∀ u v : Fin G.n, J.Adj u v ↔ u ∈ U ∧ v ∈ U ∧
      (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v)) := by
    intro u v
    rw [PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin.retainedPin_fromRel_adj]
    constructor
    · rintro ⟨hne, ⟨hu, hv, h⟩ | ⟨hv, hu, h⟩⟩
      · exact ⟨hu, hv, h⟩
      · refine ⟨hu, hv, ?_⟩
        rcases h with ⟨hE, hadj⟩ | ⟨hvC, huC, _⟩
        · exact Or.inl ⟨hE.symm, hadj.symm⟩
        · exact Or.inr ⟨huC, hvC, hne⟩
    · rintro ⟨hu, hv, h⟩
      refine ⟨?_, Or.inl ⟨hu, hv, h⟩⟩
      rcases h with ⟨_, hadj⟩ | ⟨_, _, hne⟩
      · exact G.graph.ne_of_adj hadj
      · exact hne
  have hJ_mem : ∀ u v : Fin G.n, J.Adj u v → u ∈ U ∧ v ∈ U := by
    intro u v huv
    have h := (hJ_iff u v).mp huv
    exact ⟨h.1, h.2.1⟩
  have hJ_C : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → J.Adj u v := by
    intro u hu v hv hne
    exact (hJ_iff u v).mpr ⟨Finset.mem_union_right E hu, Finset.mem_union_right E hv, Or.inr ⟨hu, hv, hne⟩⟩
  have hJ_pasting : ∀ x ∈ E ∪ C, ∀ y ∈ E ∪ C,
      J.Adj x y ↔ (G.graph.Adj x y ∧ (x ∈ E ∨ y ∈ E)) ∨ (x ∈ C ∧ y ∈ C ∧ x ≠ y) := by
    intro x hx y hy
    rw [hJ_iff x y]
    simp only [U, hx, hy, true_and, and_comm]
  let B' : Finset (Fin G.n) := univ \ (E ∪ G.boundary E)
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  have hEB'_sep : G.Separated E B' := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro e he hb
      simp only [B', mem_sdiff, mem_univ, mem_union, not_or, true_and] at hb
      exact hb.1 he
    · intro e he b hb hadj
      simp only [B', mem_sdiff, mem_univ, mem_union, not_or, true_and] at hb
      exact hb.2 ((hbdSpec b).mpr ⟨hb.1, e, he, hadj⟩)
  have hB'ne : B'.Nonempty := by
    obtain ⟨b0, hb0⟩ := hBne
    refine ⟨b0, ?_⟩
    simp only [B', mem_sdiff, mem_univ, mem_union, not_or, true_and]
    have hb0A : b0 ∉ A := fun h => Finset.disjoint_left.mp hsep.1 h hb0
    have hb0T : b0 ∉ T := by
      intro hb0T
      rw [← hbdA] at hb0T
      have ⟨a0, ha0, hadj⟩ := ((by simp [C21.Graph.boundary, C21.vertexBoundary] : b0 ∈ G.boundary A ↔ b0 ∉ A ∧ ∃ a0 ∈ A, G.graph.Adj a0 b0).mp hb0T).2
      exact hsep.2 a0 ha0 b0 hb0 hadj
    refine ⟨fun h => hb0A (hEA h), fun hbd => ?_⟩
    rw [hbdE] at hbd
    rcases Finset.mem_union.mp hbd with hW | hs
    · refine hb0T ?_
      rw [hTunion]
      exact Finset.mem_union_left _ hW
    · rcases Finset.mem_image.mp hs with ⟨i, _, hi⟩
      have hsi := (hQ i).2.1
      have hQi := (hQ i).2.2.1
      rw [hi] at hsi
      have hmem := hQi hsi
      rcases Finset.mem_insert.mp hmem with rfl | hb0A'
      · refine hb0T ?_
        rw [hTunion]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · exact hb0A hb0A'
  have hbdE_part : ∀ x, x ∈ G.boundary E ↔ x ∉ E ∧ x ∉ B' := by
    intro x
    simp only [B', mem_sdiff, mem_univ, mem_union, not_or, true_and, not_and, not_not]
    constructor
    · intro hx
      exact ⟨fun hxE => Finset.disjoint_left.mp hEdisj_bd hxE hx, fun _ => hx⟩
    · rintro ⟨hxE, h⟩
      exact h hxE
  obtain ⟨hUcard, hUconn⟩ :=
    PaperFour.ThreeRootPastingHostConnectivity.three_root_pasting_host_connectivity
      G (G.boundary E) E B' C J hkconn hbdEcard hEB'_sep hEne hB'ne hbdE_part hCsub_bd hCcard hJ_pasting
  have hJEconn_aux : ∀ u v : Fin G.n, Within G.graph (fun z : Fin G.n => z ∈ E) u v →
      v ∈ E ∧ Within J (fun z : Fin G.n => z ∈ E) u v := by
    intro u v huv
    induction huv with
    | refl hx =>
      exact ⟨hx, Within.refl hx⟩
    | step _ hadj hz ih =>
      refine ⟨hz, Within.step ih.2 ?_ hz⟩
      exact (hJ_iff _ _).mpr ⟨Finset.mem_union_left C ih.1, Finset.mem_union_left C hz, Or.inl ⟨Or.inl ih.1, hadj⟩⟩
  have hJEconn : ∀ u ∈ E, ∀ v ∈ E, Within J (fun z : Fin G.n => z ∈ E) u v :=
    fun u hu v hv => (hJEconn_aux u v (hEconn u hu v hv)).2
  have hEcontacts : ∀ x ∈ F, (E.filter (fun v => G.graph.Adj v x)).Nonempty := by
    intro x hx
    have hxbd : x ∈ G.boundary E := hWsub_bd (hFW hx)
    obtain ⟨v, hvE, hvx⟩ := ((hbdSpec x).mp hxbd).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hvE, hvx⟩⟩
  have hEB_sep : G.Separated E B :=
    ⟨Finset.disjoint_of_subset_left hEA hsep.1, fun e he b hb => hsep.2 e (hEA he) b hb⟩
  have hplanar_x : ∀ x ∈ F, planar (Fin G.n) (add J x (insert a (insert b (E.filter (fun v => G.graph.Adj v x))))) := by
    intro x hx
    have hxC : x ∉ C := fun hxC => Finset.disjoint_left.mp hWdisjC (hFW hx) hxC
    have hxa : x ≠ a := fun h => hxC (by simp [C, h])
    have hxb : x ≠ b := fun h => hxC (by simp [C, h])
    have hxc : x ≠ c := fun h => hxC (by simp [C, h])
    have hNodup_abcx : [a, b, c, x].Nodup := by
      simp [hab, hac, hbc, hxa.symm, hxb.symm, hxc.symm]
    have hEdisj_abcx : Disjoint E ({a, b, c, x} : Finset (Fin G.n)) := by
      refine Finset.disjoint_of_subset_right ?_ hEdisj_bd
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hCsub_bd (by simp [C])
      · exact hCsub_bd (by simp [C])
      · exact hCsub_bd (by simp [C])
      · exact hWsub_bd (hFW hx)
    let s4 : Fin 4 → Fin G.n := fun i => ([a, c, b, x] : List (Fin G.n)).get i
    have hs4_0 : s4 0 = a := rfl
    have hs4_1 : s4 1 = c := rfl
    have hs4_2 : s4 2 = b := rfl
    have hs4_3 : s4 3 = x := rfl
    have hs4_inj : Function.Injective s4 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [s4] at hij ⊢
      all_goals exact absurd hij (by simp [hab, hac, hbc, hxa, hxb, hxc, hab.symm, hac.symm, hbc.symm, hxa.symm, hxb.symm, hxc.symm])
    have hD_eq : (univ : Finset (Fin 4)).image s4 = ({a, b, c, x} : Finset (Fin G.n)) := by
      ext z
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
    have hDsub : (univ : Finset (Fin 4)).image s4 ⊆ G.boundary E := by
      rw [hD_eq]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hCsub_bd (by simp [C])
      · exact hCsub_bd (by simp [C])
      · exact hCsub_bd (by simp [C])
      · exact hWsub_bd (hFW hx)
    have hnlinks4 : ¬ links E (G.boundary E) (s4 0) (s4 2) (s4 1) (s4 3) := by
      rw [hs4_0, hs4_2, hs4_1, hs4_3]
      rintro ⟨X, Y, hX, hY, hXY, hXT, hYT, hQxy⟩
      refine hfailE x hx ⟨X, Y, hX, hY, hXY, hXT, hYT, ?_, ?_⟩
      · exact hQxy X (by simp)
      · exact hQxy Y (by simp)
    have hcone4 := h4wheel E s4 hEB_sep hbdEcard hs4_inj hDsub hnlinks4
    have hUR_eq : E ∪ (univ : Finset (Fin 4)).image s4 = insert x U := by
      rw [hD_eq]
      ext z
      simp [U, C]
      tauto
    have hH_eq :
        SimpleGraph.fromRel (fun u v : Fin G.n =>
          (u ∈ E ∪ (univ : Finset (Fin 4)).image s4 ∧ v ∈ E ∪ (univ : Finset (Fin 4)).image s4 ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
          ∃ i : Fin 4, u = s4 i ∧ v = s4 (i + 1)) =
        SimpleGraph.fromRel (fun u v : Fin G.n =>
          (u ∈ insert x U ∧ v ∈ insert x U ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
          ∃ i : Fin 4, u = s4 i ∧ v = s4 (i + 1)) := by
      rw [hUR_eq]
    have hK_eq :
        cone
          (SimpleGraph.fromRel (fun u v : Fin G.n =>
            (u ∈ E ∪ (univ : Finset (Fin 4)).image s4 ∧ v ∈ E ∪ (univ : Finset (Fin 4)).image s4 ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
            ∃ i : Fin 4, u = s4 i ∧ v = s4 (i + 1)))
          ((univ : Finset (Fin 4)).image s4) =
        SimpleGraph.fromRel (fun u v : Option (Fin G.n) =>
          (∃ y z : Fin G.n, u = some y ∧ v = some z ∧
            (SimpleGraph.fromRel (fun u v : Fin G.n =>
              (u ∈ insert x U ∧ v ∈ insert x U ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
              ∃ i : Fin 4, u = s4 i ∧ v = s4 (i + 1))).Adj y z) ∨
          (u = none ∧ ∃ y ∈ ({a, b, c, x} : Finset (Fin G.n)), v = some y)) := by
      dsimp only [cone]
      rw [hH_eq, hD_eq]
    dsimp only at hcone4
    rw [hK_eq] at hcone4
    exact PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin.four_wheel_contracts_to_triangle_core_with_retained_pin
      G E a b c x J hNodup_abcx hEdisj_abcx hJ_iff hcone4
  obtain ⟨L, hLE, hLcov, hLcone⟩ :=
    PaperFour.TriangleCoreCollectsFailedPinContactsInOneFace.triangle_core_collects_failed_pin_contacts_in_one_face
      G E F a b c J hNodup_abc hEdisjC hFdisjU hFne hEcontacts hJ_mem hJ_C hJEconn hUcard hUconn hfaces hplanar_x
  exact ⟨E, L, a, b, c, hEA, hEcard, hLE, hNodup_abc, hWdisjC, hEdisjC, hbdE_eq, hnadjs, hEneighC, hLcov, hUconn, hLcone⟩

end PaperFour.PinnedCliqueFailuresProduceCommonCoreCone

#print axioms PaperFour.PinnedCliqueFailuresProduceCommonCoreCone.pinned_clique_failures_produce_common_core_cone
