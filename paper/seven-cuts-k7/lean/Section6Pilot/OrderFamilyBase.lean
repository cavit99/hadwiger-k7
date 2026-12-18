import Section6Pilot.OrderFamilyRims
import Section6Pilot.TradeFamily

/-! The guard and the two actual rims for rules.py:add_patterns/add_ordering. -/
namespace Section6Pilot.OrderFamily
open C21 C21.Graph Finset Section6Pilot.Trade
open scoped Classical
variable {G : Graph} {A B T U I J : Finset (Fin G.n)} {p q z t : Fin G.n}
  (e : Fin 7 ≃ ↥T)

private theorem rainbow
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (g : Fin G.n → Fin 6) (hg : Proper G (A ∪ T) g) (hu : ∀ x ∈ U, g x = 0)
    (hd : Disjoint (U.image g) (({p,q,z,t} : Finset _).image g))
    (hi : Set.InjOn g (↑({p,q,z,t} : Finset _) : Set (Fin G.n))) :
    Own G e A (pattern p q z t (fun _ => 0) 1 4 2 3) := by
  let W : Finset (Fin G.n) := {p,q,z,t}
  let w := pattern p q z t (fun _ => 0) 1 4 2 3
  have wu (x) (hx : x ∈ U) : w x = 0 := by
    have h := disjoint_left.mp dis hx
    simp only [mem_insert,mem_singleton,not_or] at h
    simp [w,pattern,h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hw (x) (hx : x ∈ W) : w x ≠ 0 := by
    simp only [W,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> simp [w,pattern] <;> split_ifs <;> decide
  have wi : Set.InjOn w (↑W : Set (Fin G.n)) := by
    intro x hx y hy
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    obtain ⟨⟨a,b,c⟩,⟨d,k⟩,l,_⟩ := nd
    simp only [mem_coe,W,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      simp [w,pattern,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm k,Ne.symm l]
  have diff (x) (hx : x ∈ U) (y) (hy : y ∈ W) : g x ≠ g y := by
    intro h
    exact disjoint_left.mp hd (h ▸ mem_image_of_mem g hx) (mem_image_of_mem g hy)
  apply (own_iff e _).mpr
  have rel : ∀ x ∈ T, ∀ y ∈ T, g x = g y ↔ w x = w y := by
    intro x hx y hy
    rw [part] at hx hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · simp [hu x hx,hu y hy,wu x hx,wu y hy]
    · rw [wu x hx]
      exact iff_of_false (diff x hx y hy) (hw y hy).symm
    · rw [wu y hy]
      exact iff_of_false (diff y hy x hx).symm (hw x hx)
    · exact ⟨fun h => congrArg w (hi hx hy h), fun h => congrArg g (wi hx hy h)⟩
  obtain ⟨σ,hσ⟩ := PaperFour.AllGlue.exists_equiv_carry g w T rel
  exact ⟨σ ∘ g,fun x hx y hy a => σ.injective.ne (hg x hx y hy a),hσ⟩

theorem actual
    (crit : SevenColour.CriticalAt 6 G) (hk : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (card : U.card = 3)
    (alpha : ∀ H ⊆ T, G.graph.IsIndepSet (↑H : Set (Fin G.n)) → H.card ≤ 3)
    (hz : G.graph.Adj z p ∨ G.graph.Adj z q) (ht : G.graph.Adj t p ∨ G.graph.Adj t q)
    (start : Own G e A (pattern p q z t (fun _ => 0) 1 1 2 3))
    (blocked : ¬ Own G e A (pattern p q z t (fun _ => 0) 1 4 2 3)) :
    ¬ G.graph.Adj z t ∧
    ∃ (f : Fin G.n → Fin 6) (R S : Finset (Fin G.n)) (l : G.graph.Walk z t),
      let L := l.support.toFinset
      Proper G (A ∪ T) f ∧ (∀ u ∈ U, f u = 0) ∧ f p = 1 ∧ f q = 1 ∧ f z = 2 ∧ f t = 3 ∧
      l.IsPath ∧ R ∪ S ⊆ A ∪ T ∧ L ⊆ (A ∪ T) \ R ∧ R ∩ T = {p,q} ∧ L ∩ T = {z,t} ∧
      (∀ a b, a ∈ R → b ∈ R → Within G.graph (fun w => w ∈ R) a b) ∧
      Within G.graph (fun w => w ∈ S) p q ∧
      (∀ w ∈ R, f w = 1 ∨ f w = 4) ∧ (∀ w ∈ S, f w = 1 ∨ f w = 5) ∧
      (∀ w ∈ L, f w = 2 ∨ f w = 3) := by
  obtain ⟨f,hf,h0,fp,fq,fz,ft⟩ := (pattern_iff e nd part dis _ _ _ _ _).mp start
  obtain ⟨h,r,l,_,hl,sub,dr,rt,lt,conn,rc,lc,link⟩ :=
    PaperFour.OrderFamilyRims.rims_of_endpoint_contacts G T A B U p q z t f
      crit hk sep cut ha hb nd part dis card alpha hz ht hf h0 fp fq fz ft
      (fun ⟨g,hg,hu,hd,hi⟩ => blocked (rainbow e nd part dis g hg hu hd hi))
  let S := (A ∪ T).filter (fun w => f w = 1 ∨ f w = 5)
  refine ⟨h,f,r.support.toFinset,S,l,hf,h0,fp,fq,fz,ft,hl,
    union_subset (union_subset_iff.mp sub).1 (filter_subset _ _),?_,rt,lt,
    fun a b ha' hb' => conn a ha' b hb',?_,rc,fun w hw => (mem_filter.mp hw).2,lc⟩
  · exact fun w hw => mem_sdiff.mpr ⟨(union_subset_iff.mp sub).2 hw,disjoint_right.mp dr hw⟩
  · exact link.mono fun _ h' => mem_filter.mpr h'

/-- rules.py:404. -/
theorem add_patterns
    (crit : SevenColour.CriticalAt 6 G) (hk : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (nd : [p,q,z,t].Nodup) (part : T = U ∪ {p,q,z,t}) (dis : Disjoint U {p,q,z,t})
    (card : U.card = 3)
    (alpha : ∀ H ⊆ T, G.graph.IsIndepSet (↑H : Set (Fin G.n)) → H.card ≤ 3)
    (hz : G.graph.Adj z p ∨ G.graph.Adj z q) (ht : G.graph.Adj t p ∨ G.graph.Adj t q)
    (start : Own G e A (pattern p q z t (fun _ => 0) 1 1 2 3))
    (edge : G.graph.Adj z t) :
    Own G e A (pattern p q z t (fun _ => 0) 1 4 2 3) := by
  by_contra h
  exact (actual e crit hk sep cut ha hb nd part dis card alpha hz ht start h).1 edge

#print axioms actual
#print axioms add_patterns
end Section6Pilot.OrderFamily
