import Section6Pilot.PairedQuotient
import PaperFour.AllGlue

/-! Section 6, paired_colours. One choice of forest precedes both universal
quantifiers. Names may be unused; any pairing (and either order) is allowed. -/
namespace Section6Pilot.Paired
open C21 C21.Graph Finset Section6Pilot.Family
open scoped Classical

abbrev Pairing := Fin 6 ≃ (Fin 3 × Bool)
def pair (p : Pairing) (c : Fin 6) := (p c).1
def flip (p : Pairing) (u : Bool) (c : Fin 6) : Fin 6 :=
  p.symm ((p c).1, if u then !(p c).2 else (p c).2)

theorem flip_pair (p : Pairing) (u : Bool) (c : Fin 6) :
    pair p (flip p u c) = pair p c := by simp [pair,flip]

theorem flip_inj (p : Pairing) (u : Bool) : Function.Injective (flip p u) := by
  apply Function.Involutive.injective
  intro c
  cases u <;> simp [flip]

variable {G : Graph} {A B T : Finset (Fin G.n)} {t : I ≃ ↥T}
  {w : I → Fin 6} {E : Finset Edge}

/-- All masks, including complements, rather than keeping one component
per pair fixed as in the reduced enumeration. -/
def Switches (G : Graph) {T : Finset (Fin G.n)} (t : I ≃ ↥T)
    (A : Finset (Fin G.n)) (w : I → Fin 6) (p : Pairing) (E : Finset Edge) :=
  ∀ u, Respects (Base G t (pair p ∘ w)) u → Flat E u →
    blocks (fun i => flip p (u i) (w i)) ∈ family G t A

def Projects (G : Graph) {T : Finset (Fin G.n)} (t : I ≃ ↥T)
    (B : Finset (Fin G.n)) (E : Finset Edge) :=
  ∀ H ⊆ E, (∀ i j, Linked H i j → ¬ G.graph.Adj (t i) (t j)) →
    ∃ q ∈ family G t B, Supports E H q

theorem paired_colours (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (own : blocks w ∈ family G t A) (p : Pairing) :
    ∃ E, Forest G t (pair p ∘ w) E ∧ Switches G t A w p E ∧ Projects G t B E := by
  obtain ⟨g,hg,eq⟩ := own
  have matchw : ∀ i ∈ univ, ∀ j ∈ univ, g (t i) = g (t j) ↔ w i = w j := by
    intro i _ j _
    rw [← same_block (fun k => g (t k)) i j, ← same_block w i j, eq]
  obtain ⟨σ,hσ⟩ := PaperFour.AllGlue.exists_equiv_carry (fun i => g (t i)) w univ matchw
  let f := σ ∘ g
  have term (i) : f (t i) = w i := hσ i (mem_univ _)
  let L := pair p ∘ f
  let l := pair p ∘ w
  obtain ⟨D,b,closed⟩ := grow (G := G) t A L
  obtain ⟨E,F,touch,span⟩ := forest (G := G) t D l
  refine ⟨E,F,?_,contractions crit sep cut ha hb b F touch⟩
  intro u base flat
  obtain ⟨v,hv,out⟩ := b.extend u false
  have inside (i x) (hx : x ∈ D i) : L x = l i :=
    (b.same i x hx).trans (congrArg (pair p) (term i))
  have agree : ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → L x = L y → v x = v y := by
    intro x hx y hy a h
    by_cases m : ∃ i, x ∈ D i
    · obtain ⟨i,hi⟩ := m
      obtain ⟨j,hj⟩ := closed i _ hi y hy a h
      rw [hv i x hi, hv j y hj]
      exact span u base flat i j ((inside i x hi).symm.trans (h.trans (inside j y hj)))
        ⟨x,hi,y,hj,a⟩
    · have n : ¬ ∃ j, y ∈ D j := fun ⟨j,hj⟩ => m (closed j _ hj x hx a.symm h.symm)
      rw [out x m, out y n]
  refine ⟨fun x => flip p (v x) (f x), ?_, congrArg blocks (funext ?_)⟩
  · intro x hx y hy a h
    have e : L x = L y := (flip_pair p _ _).symm.trans
      ((congrArg (pair p) h).trans (flip_pair p _ _))
    change flip p (v x) (f x) = flip p (v y) (f y) at h
    rw [agree x hx y hy a e] at h
    exact hg x hx y hy a (σ.injective (flip_inj p _ h))
  · intro i
    change flip p (v (t i)) (f (t i)) = _
    rw [hv _ _ (b.root i), term i]

#check paired_colours
#print axioms paired_colours
end Section6Pilot.Paired
