module

public import Paper2.ExtNT2016.CoreTripod
public import Paper2.ExtNT2016.LocalVaneProtection
public import Paper2.ExtNT2016.StarReplacement
public import Paper2.ExtNT2016.TriadLocalisation

/-! An exterior tripod can move the branch centre while preserving all
nonincident marked rungs and their two hub contacts. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private def threeIncidentEdges (b : LadderVertex) : Fin 3 → IncidentEdge b :=
  ![⟨.rim b.1 (b.2 - 1), Or.inr (by simp [LadderEdge.finish])⟩,
    ⟨.rim b.1 b.2, Or.inl rfl⟩, ⟨.rung b.2, by
      obtain ⟨s, j⟩ := b
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl⟩]

private theorem threeIncidentEdges_surj (b : LadderVertex) : Function.Surjective (threeIncidentEdges b) := by
  rintro ⟨e, he⟩
  cases e with
  | rim s j =>
    rcases he with he | he
    · refine ⟨1, Subtype.ext ?_⟩
      have hs : b.1 = s := congrArg Prod.fst he
      have hj : b.2 = j := congrArg Prod.snd he
      change LadderEdge.rim b.1 b.2 = .rim s j
      rw [hs, hj]
    · refine ⟨0, Subtype.ext ?_⟩
      have hs : b.1 = s := congrArg Prod.fst he
      have h' : b.2 = j + 1 := congrArg Prod.snd he
      have hj : b.2 - 1 = j := by
        rw [h', add_sub_cancel_right]
      change LadderEdge.rim b.1 (b.2 - 1) = .rim s j
      rw [hs, hj]
  | rung j =>
    refine ⟨2, Subtype.ext ?_⟩
    change LadderEdge.rung b.2 = .rung j
    rcases he with he | he
    · have hj : b.2 = j := congrArg Prod.snd he
      rw [hj]
    · have hj : b.2 = j := congrArg Prod.snd he
      rw [hj]

/-- The incoming rim, outgoing rim and rung at a specified centre. -/
@[no_expose] noncomputable def starEdgeAt (s : Fin 2) (i : Fin 104) : Fin 3 ≃ IncidentEdge (s, i + 1) :=
  Equiv.ofBijective (threeIncidentEdges (s, i + 1)) ⟨by
    intro j k h
    have hn : i ≠ i + 1 := by
      intro he
      have he' := congrArg Fin.val he
      change i.val = (i.val + 1) % 104 at he'
      omega
    have hval := congrArg Subtype.val h
    fin_cases j <;> fin_cases k <;>
      simp [threeIncidentEdges, add_sub_cancel_right, hn, Ne.symm hn] at hval ⊢,
    threeIncidentEdges_surj _⟩

@[simp] theorem starEdgeAt_zero (s : Fin 2) (i : Fin 104) :
    (starEdgeAt s i 0).val = .rim s i := by
  change LadderEdge.rim s ((i + 1) - 1) = .rim s i
  rw [add_sub_cancel_right]

@[simp] theorem starEdgeAt_one (s : Fin 2) (i : Fin 104) :
    (starEdgeAt s i 1).val = .rim s (i + 1) := by
  unfold starEdgeAt
  rfl

@[simp] theorem starEdgeAt_two (s : Fin 2) (i : Fin 104) :
    (starEdgeAt s i 2).val = .rung (i + 1) := by
  unfold starEdgeAt
  rfl

noncomputable def starArmAt (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104) (j : Fin 3) :
    G.Walk (S.vertex (s, i + 1)) (S.vertex (otherEndAt (s, i + 1) (starEdgeAt s i j).val)) :=
  LadderStarArms.oldArm S (starEdgeAt s i j)

theorem starArmAt_path (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104) (j : Fin 3) :
    (starArmAt S s i j).IsPath :=
  LadderStarArms.oldArm_isPath S (starEdgeAt s i j)

theorem starArmAt_mem (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104) (j : Fin 3) (x : V) :
    x ∈ (starArmAt S s i j).support ↔ x ∈ (S.path (starEdgeAt s i j).val).support :=
  LadderStarArms.mem_oldArm_support S (starEdgeAt s i j) x

theorem starArmAt_meet (S : LadderSubdivision G) (s : Fin 2) (i : Fin 104)
    (j k : Fin 3) (hjk : j ≠ k) (x : V) (hx : x ∈ (starArmAt S s i j).support)
    (hy : x ∈ (starArmAt S s i k).support) : x = S.vertex (s, i + 1) := by
  by_contra hn
  apply hjk ((starEdgeAt s i).injective (Subtype.ext ?_))
  exact segment_eq_of_two_common S hn ((starArmAt_mem S s i j x).mp hx)
    ((branch_on_edge S _ _).mpr (starEdgeAt s i j).property) ((starArmAt_mem S s i k x).mp hy)
    ((branch_on_edge S _ _).mpr (starEdgeAt s i k).property)

/-- An attachment on each incident segment of a star can be used for a
triad exchange while retaining all nonincident vane bags. -/
theorem exists_protected_triad_exchange (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (b : LadderVertex)
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hLocal : componentFeet S (componentVerts C) ⊆ starVertices S b)
    (foot : IncidentEdge b ↪ V) (hOn : ∀ e, foot e ∈ (S.path e.val).support)
    (hAway : ∀ e, foot e ≠ S.vertex b)
    (hAttach : ∀ e, foot e ∈ componentFeet S (componentVerts C)) :
    ∃ A : LadderStarArms S b, A.foot = foot ∧ A.centre ∈ componentVerts C ∧
      Nonempty (RetainedVanes A.replace hubs (nonincidentMarks b)) := by
  let : Finite (IncidentEdge b) := Finite.of_surjective (threeIncidentEdges b) (threeIncidentEdges_surj b)
  have hcard : Nat.card (IncidentEdge b) ≤ 3 := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective (threeIncidentEdges b) (threeIncidentEdges_surj b)
  have hout (e : IncidentEdge b) : foot e ∉ componentVerts C := fun he =>
    componentVerts_outside C he (Or.inl (segment_subset S e.val (hOn e)))
  have hfeet (e : IncidentEdge b) : ∃ x ∈ componentVerts C, G.Adj x (foot e) := by
    obtain ⟨x, hx, hadj⟩ := (hAttach e).2
    exact ⟨x, hx, hadj.symm⟩
  obtain ⟨z, hz, arm, ha, hmeet⟩ := exists_core_tripod _ (componentVerts_connected C) hcard foot hout hfeet
  let A : LadderStarArms S b :=
    { centre := z
      centre_off := fun h => componentVerts_outside C hz (Or.inl h)
      foot := foot
      foot_on := hOn
      foot_away := hAway
      arm := arm
      arm_path := fun e => (ha e).1
      arm_off := fun e x hx hxf hS => componentVerts_outside C
        (((ha e).2 x hx).resolve_right hxf) (Or.inl hS)
      arms_meet := fun ⦃e f⦄ hne x hx hy => hmeet e f hne x hx hy }
  refine ⟨A, rfl, hz, exists_retainedVanes_after_local_rerouting M hM b A.replace
    (fun _ => A.replace_vertex_of_ne) (fun _ => A.replace_segmentVerts) ?_⟩
  intro x hx
  rcases A.replace_carrier_subset hx with hx | ⟨e, he⟩
  · exact Or.inl hx
  · rcases (ha e).2 x he with hc | he'
    · exact Or.inr ⟨C, hc, hLocal⟩
    · exact Or.inl (he' ▸ segment_subset S e.val (hOn e))

theorem localTriad_star_attachments
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hco : ∀ x ∈ componentFeet S (componentVerts C),
      ∀ y ∈ componentFeet S (componentVerts C), Cofacial S x y)
    (hT : LocalTriadFeet S (componentFeet S (componentVerts C))) :
    ∃ (s : Fin 2) (i : Fin 104) (f : IncidentEdge (s, i + 1) ↪ V),
      (∀ e, f e ∈ (S.path e.val).support) ∧
      (∀ e, f e ≠ S.vertex (s, i + 1)) ∧
      (∀ e, f e ∈ componentFeet S (componentVerts C)) ∧
      componentFeet S (componentVerts C) ⊆ starVertices S (s, i + 1) := by
  classical
  obtain ⟨s, i, x, y, z, hx, hy, hz, hxs, hys, hzs, hn⟩ := hT
  let b : LadderVertex := (s, i + 1)
  have hxr : x ∈ (LadderFace.rim s).boundary S := ⟨.rim s i, rfl, hxs⟩
  have hyr : y ∈ (LadderFace.rim s).boundary S := ⟨.rim s (i + 1), rfl, hys⟩
  have hxc : x ≠ S.vertex b := by
    rintro rfl
    exact hn (.cell (i + 1)) ⟨(cell_face_at_branch S s (i + 1) (i + 1)).mpr (Or.inl rfl),
      ⟨.rim s (i + 1), rfl, hys⟩, ⟨.rung (i + 1), Or.inl rfl, hzs⟩⟩
  have hyc : y ≠ S.vertex b := by
    rintro rfl
    exact hn (.cell i) ⟨⟨.rim s i, rfl, hxs⟩,
      (cell_face_at_branch S s i (i + 1)).mpr (Or.inr rfl), ⟨.rung (i + 1), Or.inr rfl, hzs⟩⟩
  have hzc : z ≠ S.vertex b := by
    rintro rfl
    exact hn (.rim s) ⟨hxr, hyr, (rim_face_at_branch S s s (i + 1)).mpr rfl⟩
  let feet := componentFeet S (componentVerts C)
  have hlocal : feet ⊆ starVertices S b := by
    intro w hw
    rcases cofacial_with_triad_mem_star S s i hxs hys hzs hn (hco w hw x hx)
      (hco w hw y hy) (hco w hw z hz) with H | H | H
    · exact ⟨.rim s i, Or.inr rfl, H⟩
    · exact ⟨.rim s (i + 1), Or.inl rfl, H⟩
    · refine ⟨.rung (i + 1), ?_, H⟩
      fin_cases s
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hselection (e : IncidentEdge b) :
      ∃ w ∈ (S.path e.val).support, w ≠ S.vertex b ∧ w ∈ feet := by
    obtain ⟨j, rfl⟩ := threeIncidentEdges_surj b e
    fin_cases j
    · have h : (threeIncidentEdges b 0).val = .rim s i := by
        change LadderEdge.rim s ((i + 1) - 1) = .rim s i
        rw [add_sub_cancel_right]
      exact ⟨x, h.symm ▸ hxs, hxc, hx⟩
    · exact ⟨y, hys, hyc, hy⟩
    · exact ⟨z, hzs, hzc, hz⟩
  choose f hf hfc hff using hselection
  have hfinj : Function.Injective f := by
    intro e e' he
    apply Subtype.ext
    exact segment_eq_of_two_common S (hfc e) (hf e) ((branch_on_edge S _ _).mpr e.property)
      (he.symm ▸ hf e') ((branch_on_edge S _ _).mpr e'.property)
  exact ⟨s, i, ⟨f, hfinj⟩, hf, hfc, hff, hlocal⟩

/-- A component with a local triad and pairwise cofacial attachments
admits an exchange at that triad's centre. -/
theorem exists_protected_exchange_of_localTriad (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a))
    (C : ExteriorComponent G (S.carrier.verts ∪ range hubs))
    (hco : ∀ x ∈ componentFeet S (componentVerts C),
      ∀ y ∈ componentFeet S (componentVerts C), Cofacial S x y)
    (hT : LocalTriadFeet S (componentFeet S (componentVerts C))) :
    ∃ (s : Fin 2) (i : Fin 104) (A : LadderStarArms S (s, i + 1)),
      A.centre ∈ componentVerts C ∧
      Nonempty (RetainedVanes A.replace hubs (nonincidentMarks (s, i + 1))) := by
  obtain ⟨s, i, f, hf, hfc, hff, hlocal⟩ := localTriad_star_attachments C hco hT
  obtain ⟨A, _, hc, hA⟩ := exists_protected_triad_exchange M hM (s, i + 1) C hlocal f hf hfc hff
  exact ⟨s, i, A, hc, hA⟩

end Paper2.ExtNT2016
