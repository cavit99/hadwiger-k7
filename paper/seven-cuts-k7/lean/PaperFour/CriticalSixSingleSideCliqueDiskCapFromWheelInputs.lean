import PaperFour.CriticalSixCliqueFailuresPinnedTransport
import PaperFour.ThreeRootPastingHostConnectivity
import PaperFour.FourWheelContractsToTriangleCoreWithRetainedPin
import PaperFour.TriangleCoreCollectsFailedPinContactsInOneFace
import PaperFour.CliqueCoreConeEdgeBudgetBoundsFailures
import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.InteriorCut

namespace PaperFour.CriticalSixSingleSideCliqueDiskCapFromWheelInputs
open C21 C21.Graph Finset
open scoped Classical
private theorem singleSide_mem_boundary (G : Graph) (E : Finset (Fin G.n))
    (x : Fin G.n) :
    x ∈ G.boundary E ↔ x ∉ E ∧ ∃ y ∈ E, G.graph.Adj y x := by
  classical
  first
  | exact mem_vertexBoundary G.graph E x
  | exact?
  | (simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
      and_comm, and_left_comm, and_assoc] <;> done)
  | have hn (u v : Fin G.n) : v ∈ G.neighbours u ↔ G.graph.Adj u v := by
      first
      | exact?
      | (simp [C21.Graph.neighbours, C21.Graph.graph] <;> done)
      | (simp [C21.Graph.neighbours] <;> done)
    have hsym (u v : Fin G.n) : G.graph.Adj u v ↔ G.graph.Adj v u :=
      ⟨fun h => h.symm, fun h => h.symm⟩
    simp [C21.Graph.boundary, hn, and_comm, and_left_comm, and_assoc] <;>
      first | tauto | simp [hsym]

theorem critical_six_single_side_clique_disk_cap_from_wheel_inputs : ∀ (G : Graph) (A B T W F : Finset (Fin G.n)) (r : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → PaperFour.Cut G T → G.Separated A B → B.Nonempty → 2 ≤ A.card → G.boundary A = T → T.card = 7 → W.card = 4 → Function.Injective r → Disjoint W ((univ : Finset (Fin 3)).image r) → T = W ∪ (univ : Finset (Fin 3)).image r → F ⊆ W → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → let links := fun (E Z : Finset (Fin G.n)) (a b c x : Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ E ∪ Z ∧ Y ⊆ E ∪ Z ∧ Disjoint X Y ∧ X ∩ Z = {a,b} ∧ Y ∩ Z = {c,x} ∧ (∀ Q ∈ [X,Y], ∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v); (∀ x ∈ F, ¬ links A T (r 0) (r 1) (r 2) x) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v : Fin 6 => u.val < 3 ∧ 3 ≤ v.val); let planar := fun (Z : Type) (H : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let add := fun (H : SimpleGraph (Fin G.n)) (x : Fin G.n) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun u v : Fin G.n => H.Adj u v ∨ (u = x ∧ v ∈ S)); let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun u v : Option (Fin G.n) => (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ H.Adj y z) ∨ (u = none ∧ ∃ y ∈ S, v = some y)); (∀ (E : Finset (Fin G.n)) (t : Fin 4 → Fin G.n), G.Separated E B → (G.boundary E).card = 7 → Function.Injective t → let D := (univ : Finset (Fin 4)).image t; D ⊆ G.boundary E → ¬ links E (G.boundary E) (t 0) (t 2) (t 1) (t 3) → let U := E ∪ D; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n => (u ∈ U ∧ v ∈ U ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨ ∃ i : Fin 4, u = t i ∧ v = t (i + 1)); planar (Option (Fin G.n)) (cone H D)) → (∀ (V : Finset (Fin G.n)) (H : SimpleGraph (Fin G.n)), 3 < V.card → (∀ u v : Fin G.n, H.Adj u v → u ∈ V ∧ v ∈ V) → (∀ R : Finset (Fin G.n), R ⊆ V → R.card ≤ 2 → ∀ u ∈ V \ R, ∀ v ∈ V \ R, Within H (fun z => z ∈ V \ R) u v) → planar (Fin G.n) H → ∃ faces : Finset (Finset (Fin G.n)), (∀ Q ∈ faces, Q ⊆ V) ∧ (∀ Q ⊆ V, Q.card = 3 → (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.Adj u v) → (∀ u ∈ V \ Q, ∀ v ∈ V \ Q, Within H (fun z => z ∈ V \ Q) u v) → Q ∈ faces) ∧ (∀ u v : Fin G.n, H.Adj u v → (faces.filter (fun Q => u ∈ Q ∧ v ∈ Q)).card ≤ 2) ∧ (∀ (x : Fin G.n) (S : Finset (Fin G.n)), x ∉ V → S ⊆ V → planar (Fin G.n) (add H x S) → ∃ Q ∈ faces, S ⊆ Q) ∧ (∀ Q ∈ faces, planar (Option (Fin G.n)) (cone H Q))) → (∀ (V : Finset (Fin G.n)) (K : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option (↥V)) K → K.edgeFinset.card + 6 ≤ 3 * (V.card + 1)) → F.card ≤ 2 := by
  classical
  intro G A B T W F r hcrit hk hcut hAB hB hA hAT hT hW hr hWr hTr hFW hclique
    links hfail K33 planar add cone hwheel hfaces hedge
  by_cases hF : F = ∅
  · simp [hF]
  have hFn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
  obtain ⟨E, s, Q, hEA, hEcard, hEconn, hs, hWs, hbd, hQ, hQQ, hN, hnonadj, hbad⟩ :=
    CriticalSixCliqueFailuresPinnedTransport.critical_six_clique_failures_pinned_transport
      G A B T W F r hcrit hk hAB hB hA hAT hT hW hr hWr hTr hFn hFW (by
        intro x hx hl
        obtain ⟨X, Y, hX, hY, hXY, hXZ, hYZ, hXX, hYY⟩ := hl
        refine hfail x hx ⟨X, Y, hX, hY, hXY, hXZ, hYZ, ?_⟩
        intro P hP
        have he : P = X ∨ P = Y := by simpa using hP
        rcases he with he | he
        · simpa only [he] using hXX
        · simpa only [he] using hYY)
  let a := s 0
  let b := s 1
  let c := s 2
  let C : Finset (Fin G.n) := {a,b,c}
  let U := E ∪ C
  have hab : a ≠ b := fun h => (by decide : (0 : Fin 3) ≠ 1) (hs h)
  have hac : a ≠ c := fun h => (by decide : (0 : Fin 3) ≠ 2) (hs h)
  have hbc : b ≠ c := fun h => (by decide : (1 : Fin 3) ≠ 2) (hs h)
  have hnodup : [a,b,c].Nodup := by simp [hab, hac, hbc]
  have hCimage : C = (univ : Finset (Fin 3)).image s := by
    ext y
    constructor
    · intro hy
      have he : y = a ∨ y = b ∨ y = c := by simpa [C] using hy
      rcases he with he | he | he
      · exact mem_image.mpr ⟨0, mem_univ _, he.symm⟩
      · exact mem_image.mpr ⟨1, mem_univ _, he.symm⟩
      · exact mem_image.mpr ⟨2, mem_univ _, he.symm⟩
    · intro hy
      obtain ⟨i, _, hi⟩ := mem_image.mp hy
      rw [← hi]
      fin_cases i
      · change a ∈ C
        simp [C]
      · change b ∈ C
        simp [C]
      · change c ∈ C
        simp [C]
  have hCcard : C.card = 3 := by
    rw [hCimage, Finset.card_image_of_injective _ hs] <;> simp
  have hWC : Disjoint W C := by simpa only [hCimage] using hWs
  have hbd' : G.boundary E = W ∪ C := by simpa only [hCimage] using hbd
  have hbdcard : (G.boundary E).card = 7 := by
    simp [hbd', Finset.card_union_of_disjoint hWC, hW, hCcard]
  have hCsub : C ⊆ G.boundary E := by
    intro z hz
    rw [hbd']
    exact mem_union.mpr (Or.inr hz)
  have hWsub : W ⊆ G.boundary E := by
    intro z hz
    rw [hbd']
    exact mem_union.mpr (Or.inl hz)
  have hEC : Disjoint E C := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hc
    exact ((singleSide_mem_boundary G E z).mp (hCsub hc)).1 hz
  have hFU : Disjoint F U := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxU
    rcases mem_union.mp hxU with hxE | hxC
    · exact ((singleSide_mem_boundary G E x).mp (hWsub (hFW hx))).1 hxE
    · exact Finset.disjoint_left.mp hWC (hFW hx) hxC
  have hEN : E.Nonempty := Finset.card_pos.mp (by omega)
  have hEB : G.Separated E B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hzB
      exact Finset.disjoint_left.mp hAB.1 (hEA hz) hzB
    · intro u hu v hv
      exact hAB.2 u (hEA hu) v hv
  let B' := (univ : Finset (Fin G.n)) \ (E ∪ G.boundary E)
  have hpart (z : Fin G.n) : z ∈ G.boundary E ↔ z ∉ E ∧ z ∉ B' := by
    simp only [B', mem_sdiff, mem_univ, true_and, mem_union, not_not]
    exact ⟨fun hz => ⟨((singleSide_mem_boundary G E z).mp hz).1, Or.inr hz⟩,
      fun ⟨hn, hz⟩ => hz.resolve_left hn⟩
  have hB' : B'.Nonempty := by
    obtain ⟨z, hz⟩ := hB
    refine ⟨z, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    intro hzU
    rcases mem_union.mp hzU with hzE | hzbd
    · exact Finset.disjoint_left.mp hEB.1 hzE hz
    · obtain ⟨_, y, hy, he⟩ := (singleSide_mem_boundary G E z).mp hzbd
      exact hEB.2 y hy z hz he
  have hEB' : G.Separated E B' := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hz'
      exact (mem_sdiff.mp hz').2 (mem_union.mpr (Or.inl hz))
    · intro u hu v hv huv
      have hvE : v ∉ E := fun h => (mem_sdiff.mp hv).2 (mem_union.mpr (Or.inl h))
      have hvbd := (singleSide_mem_boundary G E v).mpr ⟨hvE, u, hu, huv⟩
      exact (mem_sdiff.mp hv).2 (mem_union.mpr (Or.inr hvbd))
  let P := fun u v : Fin G.n =>
    u ∈ U ∧ v ∈ U ∧ ((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v ∨
      u ∈ C ∧ v ∈ C ∧ u ≠ v)
  let J := SimpleGraph.fromRel P
  have hJ (u v : Fin G.n) : J.Adj u v ↔ P u v := by
    change (SimpleGraph.fromRel P).Adj u v ↔ P u v
    rw [FourWheelContractsToTriangleCoreWithRetainedPin.retainedPin_fromRel_adj]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with hp | hp
      · exact hp
      · obtain ⟨hv, hu, he⟩ := hp
        rcases he with he | he
        · exact ⟨hu, hv, Or.inl ⟨he.1.symm, he.2.symm⟩⟩
        · exact ⟨hu, hv, Or.inr ⟨he.2.1, he.1, hne⟩⟩
    · intro hp
      refine ⟨?_, Or.inl hp⟩
      rcases hp.2.2 with h | h
      · exact h.2.ne
      · exact h.2.2
  obtain ⟨hUcard, hUconn⟩ :=
    ThreeRootPastingHostConnectivity.three_root_pasting_host_connectivity
      G (G.boundary E) E B' C J hk hbdcard hEB' hEN hB' hpart hCsub hCcard (by
        intro u hu v hv
        rw [hJ]
        change (u ∈ E ∪ C ∧ v ∈ E ∪ C ∧
          ((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v ∨ u ∈ C ∧ v ∈ C ∧ u ≠ v)) ↔ _
        simp only [hu, hv, true_and]
        tauto)
  have hEconnJ : ∀ u ∈ E, ∀ v ∈ E, Within J (fun z => z ∈ E) u v := by
    suffices lift : ∀ {u v}, Within G.graph (fun z => z ∈ E) u v →
        Within J (fun z => z ∈ E) u v from
      fun u hu v hv => lift (hEconn u hu v hv)
    intro u v p
    induction p with
    | refl hz => exact Within.refl hz
    | step q adj hz ih =>
      exact Within.step ih ((hJ _ _).mpr
        ⟨mem_union.mpr (Or.inl q.finish), mem_union.mpr (Or.inl hz),
          Or.inl ⟨Or.inl q.finish, adj⟩⟩) hz
  have hpin : ∀ x ∈ F, planar (Fin G.n)
      (add J x (insert a (insert b ({v ∈ E | G.graph.Adj v x})))) := by
    intro x hx
    have hxC : x ∉ C := fun h => Finset.disjoint_left.mp hWC (hFW hx) h
    have hax : a ≠ x := fun h => hxC (h ▸ (by simp [C] : a ∈ C))
    have hbx : b ≠ x := fun h => hxC (h ▸ (by simp [C] : b ∈ C))
    have hcx : c ≠ x := fun h => hxC (h ▸ (by simp [C] : c ∈ C))
    have hfour : [a,b,c,x].Nodup := by simp [hab, hac, hbc, hax, hbx, hcx]
    let t : Fin 4 → Fin G.n := fun i => [a,c,b,x].get i
    have ht : Function.Injective t := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact (hab hij).elim
        | exact (hab hij.symm).elim
        | exact (hac hij).elim
        | exact (hac hij.symm).elim
        | exact (hbc hij).elim
        | exact (hbc hij.symm).elim
        | exact (hax hij).elim
        | exact (hax hij.symm).elim
        | exact (hbx hij).elim
        | exact (hbx hij.symm).elim
        | exact (hcx hij).elim
        | exact (hcx hij.symm).elim
    have hD : (univ : Finset (Fin 4)).image t = {a,b,c,x} := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, _, hi⟩ := mem_image.mp hy
        rw [← hi]
        fin_cases i
        · change a ∈ ({a,b,c,x} : Finset _)
          simp
        · change c ∈ ({a,b,c,x} : Finset _)
          simp
        · change b ∈ ({a,b,c,x} : Finset _)
          simp
        · change x ∈ ({a,b,c,x} : Finset _)
          simp
      · intro hy
        have he : y = a ∨ y = b ∨ y = c ∨ y = x := by simpa using hy
        rcases he with he | he | he | he
        · exact mem_image.mpr ⟨0, mem_univ _, he.symm⟩
        · exact mem_image.mpr ⟨2, mem_univ _, he.symm⟩
        · exact mem_image.mpr ⟨1, mem_univ _, he.symm⟩
        · exact mem_image.mpr ⟨3, mem_univ _, he.symm⟩
    have hDsub : ({a,b,c,x} : Finset _) ⊆ G.boundary E := by
      intro y hy
      have h : y ∈ C ∨ y = x := by simpa [C, or_assoc] using hy
      rcases h with h | h
      · exact hCsub h
      · rw [h]
        exact hWsub (hFW hx)
    have hED : Disjoint E ({a,b,c,x} : Finset _) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hd
      exact ((singleSide_mem_boundary G E z).mp (hDsub hd)).1 hz
    have hR : E ∪ ({a,b,c,x} : Finset _) = insert x U := by
      ext y
      simp only [U, C, mem_insert, mem_union, mem_singleton]
      tauto
    have hnlink : ¬ links E (G.boundary E) (t 0) (t 2) (t 1) (t 3) := by
      intro hl
      obtain ⟨X, Y, hX, hY, hXY, hXZ, hYZ, hconn⟩ := hl
      exact hbad x hx ⟨X, Y, hX, hY, hXY, hXZ, hYZ,
        hconn X (by simp), hconn Y (by simp)⟩
    have htSub : (univ : Finset (Fin 4)).image t ⊆ G.boundary E := by
      rw [hD]
      exact hDsub
    have hp := hwheel E t hEB hbdcard ht htSub hnlink
    dsimp only at hp
    rw [hD, hR] at hp
    exact FourWheelContractsToTriangleCoreWithRetainedPin.four_wheel_contracts_to_triangle_core_with_retained_pin
      G E a b c x J hfour hED hJ hp
  obtain ⟨L, hLE, hcontacts, hcone⟩ :=
    TriangleCoreCollectsFailedPinContactsInOneFace.triangle_core_collects_failed_pin_contacts_in_one_face
      G E F a b c J hnodup hEC hFU hFn (by
        intro x hx
        obtain ⟨_, v, hv, he⟩ := (singleSide_mem_boundary G E x).mp (hWsub (hFW hx))
        exact ⟨v, mem_filter.mpr ⟨hv, he⟩⟩)
      (fun u v e => ⟨((hJ u v).mp e).1, ((hJ u v).mp e).2.1⟩)
      (fun u hu v hv hne => (hJ u v).mpr
        ⟨mem_union.mpr (Or.inr hu), mem_union.mpr (Or.inr hv), Or.inr ⟨hu, hv, hne⟩⟩)
      hEconnJ hUcard hUconn hfaces hpin
  have hNC : ∀ z ∈ C, 2 ≤ (E ∩ G.neighbours z).card := by
    intro z hz
    rw [hCimage] at hz
    obtain ⟨i, _, hi⟩ := mem_image.mp hz
    rw [← hi]
    exact hN i
  have hUconn₀ : ∀ u ∈ U, ∀ v ∈ U, Within J (fun z => z ∈ U) u v := by
    simpa [U] using hUconn ∅ (Finset.empty_subset _) (by simp)
  exact CliqueCoreConeEdgeBudgetBoundsFailures.clique_core_cone_edge_budget_bounds_failures
    G E W F L a b c J hk
    (CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T hcrit hT hcut)
    hnodup hEC hbd' hW hclique hFW hLE hNC hcontacts hJ hUconn₀ hcone hedge

end PaperFour.CriticalSixSingleSideCliqueDiskCapFromWheelInputs

#print axioms PaperFour.CriticalSixSingleSideCliqueDiskCapFromWheelInputs.critical_six_single_side_clique_disk_cap_from_wheel_inputs
