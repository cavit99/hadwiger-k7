import C21.HelperDeletion
import C21.HelperWeighted

/-! Components after deletion of roots and one nonroot in the minimum instance. -/

namespace C21.Graph.HelperReductions

open RootedSeparation

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

def ConnectedSet (G : Graph) (U : Finset (Fin G.n)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, Within G.graph (· ∈ U) x y

noncomputable def component (G : Graph) (S : Finset (Fin G.n)) (v : Fin G.n) : Finset (Fin G.n) := by
  classical exact Finset.univ.filter fun x => Within G.graph (· ∈ S) v x

theorem in_comp {S : Finset (Fin G.n)} {x v} :
    x ∈ component G S v ↔ Within G.graph (· ∈ S) v x := by classical simp [component]

theorem componentFacts {S : Finset (Fin G.n)} {v : Fin G.n} (hv : v ∈ S) :
    v ∈ component G S v ∧ component G S v ⊆ S ∧ ConnectedSet G (component G S v) ∧
    G.boundary (component G S v) ⊆ G.boundary S := by
  have sub : component G S v ⊆ S := fun _ h => (in_comp.mp h).finish
  refine ⟨in_comp.mpr (.refl hv),sub,?_,?_⟩
  · intro x hx y hy
    exact ((in_comp.mp hx).inComponent.reverse.trans (in_comp.mp hy).inComponent).mono
      fun _ h => in_comp.mpr h
  · intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    exact (mem_vertexBoundary _ _ _).mpr
      ⟨fun h => out (in_comp.mpr ((in_comp.mp hu).step e h)),u,sub hu,e⟩

theorem comp_disjoint {S : Finset (Fin G.n)} {v w : Fin G.n} (outside : w ∉ component G S v) :
    Disjoint (component G S v) (component G S w) :=
  Finset.disjoint_left.mpr fun _ hx hy => outside (in_comp.mpr ((in_comp.mp hx).trans (in_comp.mp hy).reverse))

private theorem slotCases (i : Fin 7) : (∃ j, i = rootSlot j) ∨ i = 5 ∨ i = 6 := by
  by_cases h : i.val < 5
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · have hi := i.isLt
    rcases (show i.val = 5 ∨ i.val = 6 by omega) with e|e
    · exact .inr (.inl (Fin.ext e))
    · exact .inr (.inr (Fin.ext e))

/-- Use the five roots as singleton bags and two disjoint connected nonroot
sets as the helpers. The first helper sees all roots, and the only allowed
missing contact is the mutual one or one root contact of the second helper. -/
theorem pieces (side : Side G r A) {U V : Finset (Fin G.n)} (ua : U ⊆ A) (va : V ⊆ A)
    (nu : U.Nonempty) (nv : V.Nonempty) (dis : Disjoint U V)
    (cu : ConnectedSet G U) (cv : ConnectedSet G V)
    (allU : rootSet r ⊆ G.boundary U)
    (other : rootSet r ⊆ G.boundary V ∨
      (∃ c : Fin 5, (rootSet r).erase (r c) ⊆ G.boundary V ∧ ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y)) :
    HasHelpers G r A := by
  classical
  let bag (i : Fin 7) (x : Fin G.n) := if h : i.val < 5 then x = r ⟨_,h⟩
    else if i = 5 then x ∈ U else x ∈ V
  have rb (j : Fin 5) (x) : bag (rootSlot j) x ↔ x = r j := by simp [bag,rootSlot,j.isLt]
  have ub (x) : bag 5 x ↔ x ∈ U := by simp [bag,show ¬(5 : Fin 7).val < 5 by decide]
  have vb (x) : bag 6 x ↔ x ∈ V := by simp [bag,show ¬(6 : Fin 7).val < 5 by decide]
  have root (j) : r j ∈ rootSet r := (mem_roots _ _).mpr ⟨j,rfl⟩
  have outU (j) : r j ∉ U := fun h => Finset.disjoint_left.mp side.disjoint (ua h) (root j)
  have outV (j) : r j ∉ V := fun h => Finset.disjoint_left.mp side.disjoint (va h) (root j)
  obtain ⟨a,ab,saw,join⟩ : ∃ a : Fin 7, a ≠ 6 ∧
      (∀ j, rootSlot j ≠ a → r j ∈ G.boundary V) ∧
      (5 ≠ a → ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y) := by
    rcases other with h|⟨c,h,e⟩
    · exact ⟨5,by decide,fun j _ => h (root j),fun t => (t rfl).elim⟩
    · exact ⟨rootSlot c,fun eq => by have := congrArg Fin.val eq; change c.val = 6 at this; omega,
        fun j ne => h (Finset.mem_erase.mpr ⟨fun eq => ne (congrArg rootSlot (r.injective eq)),root j⟩),fun _ => e⟩
  let touch (i j : Fin 7) := ∃ x y, bag i x ∧ bag j y ∧ G.graph.Adj x y
  have flip {i j} (h : touch i j) : touch j i := by
    obtain ⟨x,y,hx,hy,e⟩ := h
    exact ⟨y,x,hy,hx,e.symm⟩
  have ru (j) : touch (rootSlot j) 5 := by
    obtain ⟨_,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp (allU (root j))
    exact ⟨r j,x,(rb _ _).mpr rfl,(ub _).mpr hx,e.symm⟩
  have rv (j) (e : (helperGraph a 6).Adj (rootSlot j) 6) : touch (rootSlot j) 6 := by
    obtain ⟨_,x,hx,edge⟩ := (mem_vertexBoundary _ _ _).mp (saw j (fun eq => e.1.2 (.inl ⟨eq,rfl⟩)))
    exact ⟨r j,x,(rb _ _).mpr rfl,(vb _).mpr hx,edge.symm⟩
  have uv (e : (helperGraph a 6).Adj 5 6) : touch 5 6 := by
    obtain ⟨x,hx,y,hy,edge⟩ := join (fun eq => e.1.2 (.inl ⟨eq,rfl⟩))
    exact ⟨x,y,(ub _).mpr hx,(vb _).mpr hy,edge⟩
  refine ⟨a,6,ab,⟨{ toModel := { bag := bag, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ },
                     rooted := fun i => (rb i _).mpr rfl,
                     support := ?_ }⟩⟩
  · intro i
    rcases slotCases i with ⟨j,rfl⟩|rfl|rfl
    · exact ⟨_,(rb j _).mpr rfl⟩
    · exact nu.imp (fun _ => (ub _).mpr)
    · exact nv.imp (fun _ => (vb _).mpr)
  · intro i j x hx hy
    rcases slotCases i with ⟨i,rfl⟩|rfl|rfl <;> rcases slotCases j with ⟨j,rfl⟩|rfl|rfl
    · exact congrArg rootSlot (r.injective (((rb _ _).mp hx).symm.trans ((rb _ _).mp hy)))
    · exact (outU i ((rb _ _).mp hx ▸ (ub _).mp hy)).elim
    · exact (outV i ((rb _ _).mp hx ▸ (vb _).mp hy)).elim
    · exact (outU j ((rb _ _).mp hy ▸ (ub _).mp hx)).elim
    · rfl
    · exact (Finset.disjoint_left.mp dis ((ub _).mp hx) ((vb _).mp hy)).elim
    · exact (outV j ((rb _ _).mp hy ▸ (vb _).mp hx)).elim
    · exact (Finset.disjoint_left.mp dis ((ub _).mp hy) ((vb _).mp hx)).elim
    · rfl
  · intro i x y hx hy
    rcases slotCases i with ⟨j,rfl⟩|rfl|rfl
    · exact (((rb _ _).mp hx).trans ((rb _ _).mp hy).symm) ▸ Within.refl hx
    · exact (cu _ ((ub _).mp hx) _ ((ub _).mp hy)).mono fun _ => (ub _).mpr
    · exact (cv _ ((vb _).mp hx) _ ((vb _).mp hy)).mono fun _ => (vb _).mpr
  · intro i j e
    rcases slotCases i with ⟨i,rfl⟩|rfl|rfl <;> rcases slotCases j with ⟨j,rfl⟩|rfl|rfl
    · have h := e.2; change 5 ≤ i.val ∨ 5 ≤ j.val at h; omega
    · exact ru i
    · exact rv i e
    · exact flip (ru j)
    · exact (e.ne rfl).elim
    · exact uv e
    · exact flip (rv j e.symm)
    · exact flip (uv e.symm)
    · exact (e.ne rfl).elim
  · intro i x hx
    rcases slotCases i with ⟨j,rfl⟩|rfl|rfl
    · exact .inr ((rb _ _).mp hx ▸ root j)
    · exact .inl (ua ((ub _).mp hx))
    · exact .inl (va ((vb _).mp hx))

theorem nonemptySide (min : Minimal G r A) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with eq|h
  · have d := min.1.2.2.1
    rw [eq,density_empty] at d
    omega
  · exact h

theorem fullBoundary (min : Minimal G r A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card) : G.boundary A = rootSet r := by
  apply Finset.eq_of_subset_of_card_le min.1.1.boundary
  rw [roots_card]
  exact internal A (fun _ h => h) (nonemptySide min)

theorem connectedSide (min : Minimal G r A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card) : ConnectedSet G A := by
  intro v hv w hw
  apply Classical.byContradiction
  intro no
  obtain ⟨vC,ca,cc,bC⟩ := componentFacts (G := G) hv
  obtain ⟨wD,da,cd,bD⟩ := componentFacts (G := G) hw
  have full (x : Fin G.n) (hx : x ∈ A) : G.boundary (component G A x) = rootSet r := by
    obtain ⟨xC,sub,_,bound⟩ := componentFacts (G := G) hx
    apply Finset.eq_of_subset_of_card_le (bound.trans min.1.1.boundary)
    rw [roots_card]
    exact internal _ sub ⟨x,xC⟩
  exact min.1.2.2.2 (pieces min.1.1 ca da ⟨v,vC⟩ ⟨w,wD⟩ (comp_disjoint (fun h => no (in_comp.mp h)))
    cc cd (by rw [full v hv]) (.inl (by rw [full w hw])))

end C21.Graph.HelperReductions
