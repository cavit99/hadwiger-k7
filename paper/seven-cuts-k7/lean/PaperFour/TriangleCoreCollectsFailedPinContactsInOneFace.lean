import PaperFour.BagModel

namespace PaperFour.TriangleCoreCollectsFailedPinContactsInOneFace
open C21 C21.Graph Finset
open scoped Classical
private theorem triangleCoreMinorLift {W V : Type}
    {K : SimpleGraph W} {H H' : SimpleGraph V}
    (hle : H ≤ H') (hm : C21.IsMinor K H) : C21.IsMinor K H' := by
  have hadj : ∀ u v, H.Adj u v → H'.Adj u v := fun _ _ h => hle h
  first
  | exact?
  | have hs : C21.IsMinor H H' := by exact?
    exact?
  | have hwithin {B : V → Prop} {x y : V} (p : Within H B x y) :
        Within H' B x y := by
      induction p with
      | refl h => exact .refl h
      | step q adj hz ih => exact .step ih (hle adj) hz
    have hcontact {P Q : V → Prop}
        (h : ∃ a, P a ∧ ∃ b, Q b ∧ H.Adj a b) :
        ∃ a, P a ∧ ∃ b, Q b ∧ H'.Adj a b := by
      obtain ⟨a, ha, b, hb, he⟩ := h
      exact ⟨a, ha, b, hb, hle he⟩
    unfold C21.IsMinor at hm ⊢
    first
    | obtain ⟨M⟩ := hm
      refine ⟨?_⟩
      cases M
      constructor
      all_goals
        first
        | assumption
        | intros; apply hwithin; solve_by_elim
        | intros; apply hcontact; solve_by_elim
        | intros; exact?
        | grind
    | obtain ⟨B, hB⟩ := hm
      refine ⟨B, ?_⟩
      repeat' apply And.intro
      all_goals
        first
        | assumption
        | intros; apply hwithin; solve_by_elim
        | intros; apply hcontact; solve_by_elim
        | intros; exact?
        | grind

private theorem triangleCoreFromRelMono {V : Type} {r s : V → V → Prop}
    (h : ∀ u v, r u v → s u v) :
    SimpleGraph.fromRel r ≤ SimpleGraph.fromRel s := by
  intro u v e
  first
  | rcases e with ⟨hne, he | he⟩
    · exact ⟨hne, Or.inl (h _ _ he)⟩
    · exact ⟨hne, Or.inr (h _ _ he)⟩
  | rcases e with ⟨he | he, hne⟩
    · exact ⟨Or.inl (h _ _ he), hne⟩
    · exact ⟨Or.inr (h _ _ he), hne⟩

private theorem triangleCoreTripleCard {V : Type} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
    Finset.card_singleton]

theorem triangle_core_collects_failed_pin_contacts_in_one_face : ∀ (G : Graph) (E F : Finset (Fin G.n)) (a b c : Fin G.n) (J : SimpleGraph (Fin G.n)), [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; Disjoint E C → Disjoint F U → F.Nonempty → (∀ x ∈ F, (E.filter (fun v => G.graph.Adj v x)).Nonempty) → (∀ u v : Fin G.n, J.Adj u v → u ∈ U ∧ v ∈ U) → (∀ u ∈ C, ∀ v ∈ C, u ≠ v → J.Adj u v) → (∀ u ∈ E, ∀ v ∈ E, Within J (fun z => z ∈ E) u v) → 3 < U.card → (∀ R : Finset (Fin G.n), R ⊆ U → R.card ≤ 2 → ∀ u ∈ U \ R, ∀ v ∈ U \ R, Within J (fun z => z ∈ U \ R) u v) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v : Fin 6 => u.val < 3 ∧ 3 ≤ v.val); let planar := fun (Z : Type) (H : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let add := fun (H : SimpleGraph (Fin G.n)) (x : Fin G.n) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun u v : Fin G.n => H.Adj u v ∨ (u = x ∧ v ∈ S)); let cone := fun (H : SimpleGraph (Fin G.n)) (S : Finset (Fin G.n)) => SimpleGraph.fromRel (fun u v : Option (Fin G.n) => (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ H.Adj y z) ∨ (u = none ∧ ∃ y ∈ S, v = some y)); (∀ (V : Finset (Fin G.n)) (H : SimpleGraph (Fin G.n)), 3 < V.card → (∀ u v : Fin G.n, H.Adj u v → u ∈ V ∧ v ∈ V) → (∀ R : Finset (Fin G.n), R ⊆ V → R.card ≤ 2 → ∀ u ∈ V \ R, ∀ v ∈ V \ R, Within H (fun z => z ∈ V \ R) u v) → planar (Fin G.n) H → ∃ faces : Finset (Finset (Fin G.n)), (∀ Q ∈ faces, Q ⊆ V) ∧ (∀ Q ⊆ V, Q.card = 3 → (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.Adj u v) → (∀ u ∈ V \ Q, ∀ v ∈ V \ Q, Within H (fun z => z ∈ V \ Q) u v) → Q ∈ faces) ∧ (∀ u v : Fin G.n, H.Adj u v → (faces.filter (fun Q => u ∈ Q ∧ v ∈ Q)).card ≤ 2) ∧ (∀ (x : Fin G.n) (S : Finset (Fin G.n)), x ∉ V → S ⊆ V → planar (Fin G.n) (add H x S) → ∃ Q ∈ faces, S ⊆ Q) ∧ (∀ Q ∈ faces, planar (Option (Fin G.n)) (cone H Q))) → (∀ x ∈ F, planar (Fin G.n) (add J x (insert a (insert b (E.filter (fun v => G.graph.Adj v x)))))) → ∃ L ⊆ E, (∀ v ∈ E, ∀ x ∈ F, G.graph.Adj v x → v ∈ L) ∧ planar (Option (Fin G.n)) (cone J (insert a (insert b L))) := by
  classical
  intro G E F a b c J hnodup C U hEC hFU hF hcontact hsupp htriangle hE hU hconn
  intro K33 planar add cone hfaces hpin
  have planarOfLE {V : Type} {H H' : SimpleGraph V} (hle : H ≤ H')
      (hp : planar V H') : planar V H :=
    ⟨fun h => hp.1 (triangleCoreMinorLift hle h),
      fun h => hp.2 (triangleCoreMinorLift hle h)⟩
  obtain ⟨x₀, hx₀⟩ := hF
  let S := fun x : Fin G.n => insert a (insert b (E.filter (fun v => G.graph.Adj v x)))
  have hpJ : planar (Fin G.n) J := by
    apply planarOfLE (H' := add J x₀ (S x₀)) _ (hpin x₀ hx₀)
    intro u v e
    first
    | exact ⟨e.ne, Or.inl (Or.inl e)⟩
    | exact ⟨Or.inl (Or.inl e), e.ne⟩
  obtain ⟨faces, hfaceSub, hfaceTri, hfaceEdge, hfacePin, hfaceCone⟩ :=
    hfaces U J hU hsupp hconn hpJ
  have hab : a ≠ b := by
    intro h
    exact (List.nodup_cons.mp hnodup).1 (by simp [h])
  have hac : a ≠ c := by
    intro h
    exact (List.nodup_cons.mp hnodup).1 (by simp [h])
  have hbc : b ≠ c := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [h])
  have haC : a ∈ C := by simp [C]
  have hbC : b ∈ C := by simp [C]
  have hdiff : U \ C = E := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvU, hvC⟩ := Finset.mem_sdiff.mp hv
      exact (Finset.mem_union.mp hvU).resolve_right hvC
    · intro hv
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_union.mpr (Or.inl hv), fun hvC => Finset.disjoint_left.mp hEC hv hvC⟩
  have hCf : C ∈ faces := by
    apply hfaceTri C (fun _ hv => Finset.mem_union.mpr (Or.inr hv))
      (triangleCoreTripleCard hab hac hbc) htriangle
    simpa only [hdiff] using hE
  let D := faces.filter (fun Q => a ∈ Q ∧ b ∈ Q)
  have hCD : C ∈ D := Finset.mem_filter.mpr ⟨hCf, haC, hbC⟩
  have hD : D.card ≤ 2 := hfaceEdge a b (htriangle a haC b hbC hab)
  have pinFace : ∀ x ∈ F, ∃ Q ∈ D, S x ⊆ Q ∧ Q ≠ C := by
    intro x hx
    have hxout : x ∉ U := fun hxU => Finset.disjoint_left.mp hFU hx hxU
    have hS : S x ⊆ U := by
      intro v hv
      change v ∈ insert a (insert b (E.filter (fun w => G.graph.Adj w x))) at hv
      rcases Finset.mem_insert.mp hv with hva | hv
      · exact Finset.mem_union.mpr (Or.inr (hva.symm ▸ haC))
      rcases Finset.mem_insert.mp hv with hvb | hv
      · exact Finset.mem_union.mpr (Or.inr (hvb.symm ▸ hbC))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mp hv).1)
    obtain ⟨Q, hQ, hSQ⟩ := hfacePin x (S x) hxout hS (hpin x hx)
    refine ⟨Q, Finset.mem_filter.mpr ⟨hQ, hSQ (by simp [S]), hSQ (by simp [S])⟩,
      hSQ, ?_⟩
    intro hQC
    obtain ⟨w, hw⟩ := hcontact x hx
    have hwS : w ∈ S x := by
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr hw)))
    exact Finset.disjoint_left.mp hEC (Finset.mem_filter.mp hw).1 (hQC ▸ hSQ hwS)
  obtain ⟨Q₀, hQ₀D, hS₀, hQ₀C⟩ := pinFace x₀ hx₀
  have huniq (Q : Finset (Fin G.n)) (hQD : Q ∈ D) (hQC : Q ≠ C) : Q = Q₀ := by
    by_contra hne
    have hsub : ({C, Q₀, Q} : Finset (Finset (Fin G.n))) ⊆ D := by
      intro T hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hT
      rcases hT with h | h | h
      · simpa only [h] using hCD
      · simpa only [h] using hQ₀D
      · simpa only [h] using hQD
    have hc := Finset.card_le_card hsub
    rw [triangleCoreTripleCard (Ne.symm hQ₀C) (Ne.symm hQC) (Ne.symm hne)] at hc
    omega
  let L := E ∩ Q₀
  refine ⟨L, fun _ hv => (Finset.mem_inter.mp hv).1, ?_, ?_⟩
  · intro v hv x hx e
    obtain ⟨Q, hQD, hSQ, hQC⟩ := pinFace x hx
    have hvS : v ∈ S x :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hv, e⟩))))
    exact Finset.mem_inter.mpr ⟨hv, huniq Q hQD hQC ▸ hSQ hvS⟩
  · obtain ⟨hQ₀f, haQ₀, hbQ₀⟩ := Finset.mem_filter.mp hQ₀D
    have hspokes : insert a (insert b L) ⊆ Q₀ := by
      intro v hv
      rcases Finset.mem_insert.mp hv with h | hv
      · exact h.symm ▸ haQ₀
      rcases Finset.mem_insert.mp hv with h | hv
      · exact h.symm ▸ hbQ₀
      · exact (Finset.mem_inter.mp hv).2
    apply planarOfLE (H' := cone J Q₀) _ (hfaceCone Q₀ hQ₀f)
    dsimp only [cone]
    apply triangleCoreFromRelMono
    intro u v h
    rcases h with h | ⟨hu, y, hy, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨hu, y, hspokes hy, hv⟩

end PaperFour.TriangleCoreCollectsFailedPinContactsInOneFace

#print axioms PaperFour.TriangleCoreCollectsFailedPinContactsInOneFace.triangle_core_collects_failed_pin_contacts_in_one_face
