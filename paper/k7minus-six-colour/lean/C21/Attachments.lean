import C21.SharpExample

namespace C21

abbrev CoreVertex := Fin 4 × Bool
abbrev ExtensionVertex (k : ℕ) := CoreVertex ⊕ Fin k

private def extAdj {k : ℕ} : ExtensionVertex k → ExtensionVertex k → Prop
  | .inl a, .inl b => a.1 ≠ b.1
  | .inl a, .inr _ => a.2 = false
  | .inr _, .inl b => b.2 = false
  | .inr _, .inr _ => False

/-- Add any number of independent vertices along the four-clique of `false` vertices. -/
def extension (k : ℕ) : SimpleGraph (ExtensionVertex k) where
  Adj := extAdj
  symm := by rintro (a|a) (b|b) h <;> first | exact Ne.symm h | exact h
  loopless := by rintro (a|a) h; exact h rfl; exact h

instance {k : ℕ} : DecidableRel (extension k).Adj := by
  rintro (a|a) (b|b) <;> unfold extension extAdj <;> dsimp <;> infer_instance

instance : DecidableRel k7minus.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))))

private theorem firstEdge {V : Type*} {G : SimpleGraph V} {B : V → Prop} {x y : V}
    (p : Within G B x y) : x = y ∨ ∃ z, B z ∧ G.Adj x z := by
  induction p with
  | refl => exact Or.inl rfl
  | step _ e hz ih => rcases ih with rfl | h; exact .inr ⟨_,hz,e⟩; exact .inr h

private theorem fiveNeighbours : ∀ i : Fin 7, 5 ≤ Fintype.card {j // k7minus.Adj i j} := by decide

private theorem noLeafSingleton {k : ℕ} (M : Model k7minus (extension k)) (i : Fin 7)
    (z : Fin k) (single : ∀ x, M.bag i x → x = .inr z) : False := by
  classical
  have cover (j : {j // k7minus.Adj i j}) : ∃ a : Fin 4, M.bag j.val (.inl (a,false)) := by
    obtain ⟨x,y,hx,hy,edge⟩ := M.contact j.property
    rw [single x hx] at edge
    cases y with
    | inr y => exact False.elim edge
    | inl y =>
      rcases y with ⟨a,b⟩
      change b = false at edge
      exact ⟨a, edge ▸ hy⟩
  choose f hf using cover
  have inj : Function.Injective f := by
    intro j j' heq
    apply Subtype.ext
    exact M.exclusive (hf j) (heq ▸ hf j')
  have h := Fintype.card_le_of_injective _ inj
  have lb := fiveNeighbours i
  simp only [Fintype.card_fin] at h
  omega

private theorem anchorOfLeaf {k : ℕ} (M : Model k7minus (extension k)) (i : Fin 7)
    (z : Fin k) (hz : M.bag i (.inr z)) : ∃ a : Fin 4, M.bag i (.inl (a,false)) := by
  classical
  by_contra absent
  apply noLeafSingleton M i z
  intro x hx
  rcases firstEdge (M.connected hz hx) with eq | ⟨y,hy,edge⟩
  · exact eq.symm
  · cases y with
    | inr y => exact False.elim edge
    | inl y =>
      rcases y with ⟨a,b⟩
      change b = false at edge
      exact False.elim (absent ⟨a,edge ▸ hy⟩)

private def project {k : ℕ} (a : Fin 4) : ExtensionVertex k → CoreVertex
  | .inl x => x
  | .inr _ => (a,false)

private theorem projectEdge {k : ℕ} {x y : ExtensionVertex k} (a b : Fin 4)
    (e : (extension k).Adj x y) :
    project a x = project b y ∨ crossPolytope.Adj (project a x) (project b y) := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact .inr e
    | inr y =>
      rcases x with ⟨i,s⟩
      change s = false at e
      subst s
      by_cases h : i = b
      · subst b; exact .inl rfl
      · exact .inr h
  | inr x =>
    cases y with
    | inr y => exact False.elim e
    | inl y =>
      rcases y with ⟨j,s⟩
      change s = false at e
      subst s
      by_cases h : a = j
      · subst j; exact .inl rfl
      · exact .inr h

private theorem projectWalk {k : ℕ} (a : Fin 4) {B : ExtensionVertex k → Prop}
    (stable : ∀ z, B z → B (.inl (project a z))) {x y : ExtensionVertex k}
    (w : Within (extension k) B x y) :
    Within crossPolytope (fun v => B (.inl v)) (project a x) (project a y) := by
  induction w with
  | refl h => exact .refl (stable _ h)
  | step _ e hz ih =>
    rcases projectEdge a a e with same | edge
    · exact same ▸ ih
    · exact ih.step edge (stable _ hz)

/-- Removing every added vertex from every bag preserves a `K₇` minus one edge model. -/
theorem extensionExcludes (k : ℕ) : ¬ IsMinor k7minus (extension k) := by
  classical
  rintro ⟨M⟩
  have anchors (i : Fin 7) : ∃ a : Fin 4, ∀ z : Fin k, M.bag i (.inr z) → M.bag i (.inl (a,false)) := by
    by_cases has : ∃ z : Fin k, M.bag i (.inr z)
    · obtain ⟨z,hz⟩ := has
      obtain ⟨a,ha⟩ := anchorOfLeaf M i z hz
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun z hz => False.elim (has ⟨z,hz⟩)⟩
  choose a ha using anchors
  have stable (i : Fin 7) (x : ExtensionVertex k) (hx : M.bag i x) :
      M.bag i (.inl (project (a i) x)) := by
    cases x with
    | inl x => exact hx
    | inr z => exact ha i z hx
  apply crossPolytopeExcludes
  refine ⟨{ bag := fun i x => M.bag i (.inl x), inhabited := ?_, exclusive := ?_,
            connected := ?_, contact := ?_ }⟩
  · intro i
    obtain ⟨x,hx⟩ := M.inhabited i
    exact ⟨_,stable i x hx⟩
  · exact fun hx hy => M.exclusive hx hy
  · intro i x y hx hy
    exact projectWalk (a i) (stable i) (M.connected hx hy)
  · intro i j edge
    obtain ⟨x,y,hx,hy,exy⟩ := M.contact edge
    rcases projectEdge (a i) (a j) exy with eq | adj
    · have same := M.exclusive (stable i x hx) (eq ▸ stable j y hy)
      exact False.elim (edge.1 same)
    · exact ⟨_,_,stable i x hx,stable j y hy,adj⟩

end C21
