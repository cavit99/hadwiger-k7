import C21.RootedSeparation
import C21.Quotient

/-! Private seven-colour pilot. The public C21 source is imported unchanged. -/
namespace SevenColour
open C21 C21.Graph

abbrev K7 : SimpleGraph (Fin 7) := ⊤

def CriticalAt (k : ℕ) (G : Graph) : Prop :=
  ¬G.graph.Colorable k ∧ ∀ H : Graph, H.ProperMinor G → H.graph.Colorable k

theorem six_critical (G : Graph) : CriticalAt 6 G ↔ G.Critical := Iff.rfl

/-- The generic part of C21.Graph.minimalFailure, with palette size variable. -/
theorem minimalFailure {k : ℕ} (G : Graph) (bad : ¬G.graph.Colorable k) :
    ∃ H : Graph, H.Minor G ∧ CriticalAt k H := by
  classical
  let P (n : ℕ) := ∃ H : Graph, H.n = n ∧ H.Minor G ∧ ¬ H.graph.Colorable k
  have hn : ∃ n, P n := ⟨G.n, G, rfl, ⟨Model.identity G.graph⟩, bad⟩
  let Q (e : ℕ) := ∃ H : Graph, H.n = Nat.find hn ∧ H.edges = e ∧ H.Minor G ∧ ¬ H.graph.Colorable k
  have he : ∃ e, Q e := by
    obtain ⟨H,hnH,hm,hb⟩ := Nat.find_spec hn
    exact ⟨H.edges,H,hnH,rfl,hm,hb⟩
  obtain ⟨H,hHn,hHe,hHG,hHbad⟩ := Nat.find_spec he
  refine ⟨H, hHG, hHbad, ?_⟩
  rintro J proper
  have smaller := properMinor_decreases proper
  by_contra badJ
  have hJG := IsMinor.trans proper.1 hHG
  rcases smaller with hn' | ⟨hn',he'⟩
  · have bound := Nat.find_min' hn (show P J.n from ⟨J,rfl,hJG,badJ⟩)
    omega
  · have bound := Nat.find_min' he (show Q J.edges from ⟨J,hn'.trans hHn,rfl,hJG,badJ⟩)
    omega

def SevenConclusion : Prop := ∀ G : Graph, ¬IsMinor K7 G.graph → G.graph.Colorable 7

theorem seven_of_no_critical
    (exclude : ∀ G : Graph, ¬IsMinor K7 G.graph → CriticalAt 7 G → False) :
    SevenConclusion := by
  intro G free
  by_contra h
  obtain ⟨H, hHG, bad⟩ := minimalFailure G h
  exact exclude H (fun hm => free (hm.trans hHG)) bad

/-- What the old colouring conclusion alone buys in the new problem. -/
theorem old_scope (paper1 : ColourConclusion) (G : Graph) (bad : ¬G.graph.Colorable 7) :
    IsMinor k7minus G.graph := by
  by_contra h
  exact bad ((paper1 G h).mono (by decide : 6 ≤ 7))

theorem minus_minor_of_complete {G : Graph} (h : IsMinor K7 G.graph) :
    IsMinor k7minus G.graph := by
  obtain ⟨M⟩ := h
  exact ⟨{ M with contact := fun e => M.contact e.1 }⟩

/-- The excluded classes really differ already at order seven. -/
theorem strict_example : IsMinor k7minus k7minus ∧ ¬IsMinor K7 k7minus := by
  refine ⟨⟨Model.identity _⟩, ?_⟩
  rintro ⟨M⟩
  choose f hf using M.inhabited
  have inj : Function.Injective f := fun a b e => M.exclusive (hf a) (e ▸ hf b)
  have sur := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩
  have single (i x) (hx : M.bag i x) : x = f i := by
    obtain ⟨j, rfl⟩ := sur.2 x
    exact congrArg f (M.exclusive (hf j) hx)
  obtain ⟨a, ha⟩ := sur.2 0
  obtain ⟨b, hb⟩ := sur.2 1
  have ab : a ≠ b := fun e => (by decide : (0 : Fin 7) ≠ 1) (ha.symm.trans ((congrArg f e).trans hb))
  obtain ⟨x,y,hx,hy,edge⟩ := M.contact (show K7.Adj a b from ab)
  exact edge.2 (.inl ⟨(single a x hx).trans ha, (single b y hy).trans hb⟩)

open C21.Graph.RootedSeparation

/-- The exact labelled eight-pair interface for parts III and IV. -/
theorem eight_contacts (targets : RootedTargets) (G : Graph)
    (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (side : Side G r A) (light : Light G A) (bound : 5 ≤ density G A)
    (H : SimpleGraph (Fin 5)) (size : edgeCount H ≤ 8) :
    Nonempty (RootedModel H G r A id) := by
  apply targets G r A side light
  unfold Allowed
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨bound,size⟩)))))

/-- Restore existing root edges. The density need only pay for the missing pairs.
This also covers zero, one and two missing edges. -/
theorem fill_missing (targets : RootedTargets) (G : Graph)
    (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (side : Side G r A) (light : Light G A) (bound : (missing G r : ℤ) ≤ density G A) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) := by
  have ok : Allowed (density G A) (rootGraph G r)ᶜ := by
    unfold missing at bound
    unfold Allowed
    omega
  obtain ⟨M⟩ := targets G r A side light _ ok
  refine ⟨{ toModel := { M.toModel with contact := ?_ }, rooted := M.rooted, support := M.support }⟩
  intro i j distinct
  have ne : i ≠ j := distinct
  by_cases edge : G.graph.Adj (r i) (r j)
  · exact ⟨r i,r j,M.rooted i,M.rooted j,edge⟩
  · exact M.contact ⟨ne,edge⟩

end SevenColour
