import C21.Upper
import C21.NineCases
import C21.Slots

namespace C21
namespace Graph

noncomputable def neighbours (G : Graph) (v : Fin G.n) : Finset (Fin G.n) := by
  classical exact G.graph.neighborFinset v

theorem mem_neighbours (G : Graph) (v w : Fin G.n) : w ∈ G.neighbours v ↔ G.graph.Adj v w := by
  classical exact G.graph.mem_neighborFinset v w

theorem card_neighbours (G : Graph) (v : Fin G.n) : (G.neighbours v).card = G.deg v := rfl

private def slotAdj (G : Graph) (v : Fin G.n) (D : Finset (Fin G.n)) :
    Slot {r // r ∈ G.neighbours v} → Slot {r // r ∈ G.neighbours v} → Prop
  | .root r, .root s => G.graph.Adj r.val s.val
  | .root _, .centre | .centre, .root _ => True
  | .root r, .exterior | .exterior, .root r => r.val ∈ D
  | _, _ => False

def quotient (G : Graph) (v : Fin G.n) (D : Finset (Fin G.n)) : SimpleGraph (Slot {r // r ∈ G.neighbours v}) where
  Adj := slotAdj G v D
  symm := by constructor; rintro (r|_|_) (s|_|_) e <;> first | exact e | exact e.symm
  loopless := by constructor; rintro (r|_|_) e <;> first | exact e | exact G.graph.loopless.irrefl _ e

/-- The contracted exterior component, all neighbour singletons, the centre and every contact
are retained in one branch model in the original arbitrarily large host. -/
theorem neighbourhoodQuotient (G : Graph) {k : ℕ} (conn : KConnected k G)
    (v : Fin G.n) (order : G.deg v + 1 < G.n) : ∃ D : Finset (Fin G.n), D ⊆ G.neighbours v ∧
    k ≤ D.card ∧ IsMinor (G.quotient v D) G.graph := by
  classical
  let outside (w : Fin G.n) : Prop := w ≠ v ∧ ¬G.graph.Adj v w
  have outsideExists : ∃ w, outside w := by
    by_contra no
    have h : Finset.univ ⊆ insert v (G.neighbours v) := by
      intro w _
      by_cases eq : w = v
      · simp [eq]
      · exact Finset.mem_insert_of_mem (mem_neighbours G v w |>.mpr (by by_contra nh; exact no ⟨w,eq,nh⟩))
    have card := Finset.card_le_card h
    have bound := Finset.card_insert_le v (G.neighbours v)
    rw [Finset.card_univ, Fintype.card_fin] at card
    rw [card_neighbours] at bound
    omega
  obtain ⟨s,hs⟩ := outsideExists
  let C := Finset.univ.filter (fun w => Within G.graph outside s w)
  have inC (w : Fin G.n) : w ∈ C ↔ Within G.graph outside s w := by simp [C]
  have separated : G.Separated C {v} := by
    constructor
    · refine Finset.disjoint_left.mpr ?_
      intro w hw hv
      have ev : w = v := Finset.mem_singleton.mp hv
      exact ((inC w).mp hw).finish.1 ev
    · intro w hw y hy e
      have ev : y = v := Finset.mem_singleton.mp hy
      exact ((inC w).mp hw).finish.2 (ev ▸ e.symm)
  have base : s ∈ C := (inC s).mpr (.refl hs)
  let D := vertexBoundary G.graph C
  have count : k ≤ D.card := conn.2 C {v} ⟨s,base⟩ ⟨v,Finset.mem_singleton_self _⟩ separated
  have sub : D ⊆ G.neighbours v := by
    intro w hw
    obtain ⟨miss,z,hz,edge⟩ := (mem_vertexBoundary G.graph C w).mp hw
    rw [mem_neighbours]
    by_contra no
    have neq : w ≠ v := fun ev => ((inC z).mp hz).finish.2 (ev ▸ edge.symm)
    exact miss ((inC w).mpr (((inC z).mp hz).step edge ⟨neq,no⟩))
  let bag : Slot {r // r ∈ G.neighbours v} → Fin G.n → Prop
    | .root r, x => x = r.val
    | .centre, x => x = v
    | .exterior, x => x ∈ C
  refine ⟨D,sub,count,⟨{ bag := bag, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }⟩⟩
  · rintro (r|_|_)
    · exact ⟨r.val,rfl⟩
    · exact ⟨v,rfl⟩
    · exact ⟨s,base⟩
  · rintro (r|_|_) (t|_|_) x h j
    · exact congrArg Slot.root (Subtype.ext (h.symm.trans j))
    · exact False.elim ((mem_neighbours G v r.val |>.mp r.property).ne (j.symm.trans h))
    · exact False.elim (((inC x).mp j).finish.2 (h ▸ (mem_neighbours G v r.val |>.mp r.property)))
    · exact False.elim ((mem_neighbours G v t.val |>.mp t.property).ne (h.symm.trans j))
    · rfl
    · exact False.elim (((inC x).mp j).finish.1 h)
    · exact False.elim (((inC x).mp h).finish.2 (j ▸ (mem_neighbours G v t.val |>.mp t.property)))
    · exact False.elim (((inC x).mp h).finish.1 j)
    · rfl
  · rintro (r|_|_) x y hx hy
    · exact (hx.trans hy.symm) ▸ Within.refl hx
    · exact (hx.trans hy.symm) ▸ Within.refl hx
    · exact (((inC x).mp hx).inComponent.reverse.trans ((inC y).mp hy).inComponent).mono (fun _ h => (inC _).mpr h)
  · rintro (r|_|_) (t|_|_) e
    · exact ⟨r.val,t.val,rfl,rfl,e⟩
    · exact ⟨r.val,v,rfl,rfl,(mem_neighbours G v r.val |>.mp r.property).symm⟩
    · obtain ⟨_,x,hx,edge⟩ := (mem_vertexBoundary G.graph C _).mp e
      exact ⟨r.val,x,rfl,hx,edge.symm⟩
    · exact ⟨v,t.val,rfl,rfl,mem_neighbours G v t.val |>.mp t.property⟩
    · exact False.elim e
    · exact False.elim e
    · obtain ⟨_,x,hx,edge⟩ := (mem_vertexBoundary G.graph C _).mp e
      exact ⟨x,t.val,hx,rfl,edge⟩
    · exact False.elim e
    · exact False.elim e

theorem degreeSevenQuotient (G : Graph) (order : 9 ≤ G.n) (conn : KConnected 6 G)
    (v : Fin G.n) (degree : G.deg v = 7) : ∃ D : Finset (Fin G.n), D ⊆ G.neighbours v ∧
    6 ≤ D.card ∧ IsMinor (G.quotient v D) G.graph :=
  neighbourhoodQuotient G conn v (by omega)

/-- The remaining finite classification consists of finding one labelled profile
inside the nine-vertex quotient; the profiles themselves are kernel-verified. -/
def NineProfileCoverage : Prop := ∀ (G : Graph) (v : Fin G.n) (D : Finset (Fin G.n)),
  G.deg v = 7 → (∀ w, G.graph.Adj v w → 4 ≤ G.trianglesOn v w) →
  D ⊆ G.neighbours v → 6 ≤ D.card → ∃ r, IsMinor (NineCases.graph r) (G.quotient v D)

theorem seven_of_nine (finiteCoverage : NineProfileCoverage) : DegreeSevenBranch := by
  rintro G n conn tri ⟨v,hv⟩
  obtain ⟨D,sub,sz,model⟩ := degreeSevenQuotient G n conn v hv
  obtain ⟨r,profile⟩ := finiteCoverage G v D hv (tri v) sub sz
  exact ((NineCases.verified r).trans profile).trans model

end Graph
end C21
