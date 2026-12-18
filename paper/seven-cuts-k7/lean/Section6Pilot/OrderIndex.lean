import Section6Pilot.OrderFamily
import Section6Pilot.TradeIndex

/-! Indexed bridge for `OrderFamily.add_patterns` and `OrderFamily.add_ordering`. -/
namespace Section6Pilot.OrderIndex
open C21 C21.Graph Finset Family Trade TradeIndex OrderFamily IndexBasic Section6Pilot.Membership
open scoped Classical

variable {G : Graph} {T A B : Finset (Fin G.n)} {m : Nat} {e : V ≃ ↥T} {r : Frame}

def ordPat (r : Frame) (a : V → C) : Partition :=
  blocks (pattern r.p r.q r.z r.t a 1 1 2 3)

private theorem owns_pat (e : V ≃ ↥T) (r : Frame) (a : V → C) (a' : Fin G.n → C)
    (ha : ∀ i : V, a' (v e i) = a i) :
    ordPat r a ∈ family G e A ↔
    Own G e A (pattern (v e r.p) (v e r.q) (v e r.z) (v e r.t) a' 1 1 2 3) := by
  have eq : (fun i => pattern (v (G := G) e r.p) (v e r.q) (v e r.z) (v e r.t) a' 1 1 2 3 (v e i)) =
      pattern r.p r.q r.z r.t a 1 1 2 3 := by
    funext i
    simp only [pattern, (inj e).eq_iff, ha]
  unfold Own ordPat
  exact iff_of_eq (congrArg (fun w => blocks w ∈ family G e A) eq.symm)

def splitPred (e : V ≃ ↥T) (A B : Finset (Fin G.n)) (r : Frame) (I J : Finset V) : Prop :=
  (∀ x ∈ I, ¬ G.graph.Adj (e x) (e r.z)) ∧
  (∀ x ∈ J, ¬ G.graph.Adj (e x) (e r.t)) ∧
  ordPat r (fun x => if x ∈ I then 0 else 5) ∈ family G e A ∧
  ((∃ x ∈ J, G.graph.Adj (e x) (e r.p) ∨ G.graph.Adj (e x) (e r.q)) →
    ordPat r (fun x => if x ∈ I then 2 else 0) ∈ family G e B) ∧
  ((∃ x ∈ I, G.graph.Adj (e x) (e r.p) ∨ G.graph.Adj (e x) (e r.q)) →
    ordPat r (fun x => if x ∈ J then 3 else 0) ∈ family G e B)

def freePred (e : V ≃ ↥T) (A : Finset (Fin G.n)) (r : Frame) : Prop :=
  (∀ x ∈ univ \ W r, ordPat r (fun u => if u = x then 5 else 0) ∈ family G e A) ∧
  (∀ x ∈ univ \ W r, ∀ y ∈ univ \ W r, x ≠ y →
    ordPat r (fun u => if u = x then 5 else if u = y then 4 else 0) ∈ family G e A)

private theorem liftSplit {I J : Finset V}
    (hs : Split G e A B (v e r.p) (v e r.q) (v e r.z) (v e r.t) (I.image (v e)) (J.image (v e))) :
    splitPred e A B r I J := by
  have memI (i : V) : v (G := G) e i ∈ I.image (v e) ↔ i ∈ I := by
    simp [mem_image, (inj e).eq_iff]
  have memJ (i : V) : v (G := G) e i ∈ J.image (v e) ↔ i ∈ J := by
    simp [mem_image, (inj e).eq_iff]
  obtain ⟨hz, ht, hA, hB1, hB2⟩ := hs
  refine ⟨fun x hx => hz _ (mem_image_of_mem _ hx),
          fun x hx => ht _ (mem_image_of_mem _ hx), ?_, ?_, ?_⟩
  · exact (owns_pat e r _ _ (fun i => by simp [memI])).mpr hA
  · intro ⟨x, hx, hhit⟩
    exact (owns_pat e r _ _ (fun i => by simp [memI])).mpr (hB1 ⟨v e x, mem_image_of_mem _ hx, hhit⟩)
  · intro ⟨x, hx, hhit⟩
    exact (owns_pat e r _ _ (fun i => by simp [memJ])).mpr (hB2 ⟨v e x, mem_image_of_mem _ hx, hhit⟩)

private theorem liftSees (h : Context G e A B m) (s : sees m r = true) :
    (G.graph.Adj (v e r.z) (v e r.p) ∨ G.graph.Adj (v e r.z) (v e r.q)) ∧
    (G.graph.Adj (v e r.t) (v e r.p) ∨ G.graph.Adj (v e r.t) (v e r.q)) := by
  simp only [sees, Bool.and_eq_true, Bool.or_eq_true, h.agree _ _] at s
  exact ⟨s.1.imp (fun h => h.symm) (fun h => h.symm),
         s.2.imp (fun h => h.symm) (fun h => h.symm)⟩

theorem patterns (h : Context G e A B m) (ok : good r) (s : sees m r = true)
    (ez : Census.bit m r.z r.t = true) (start : face r 1 1 2 3 ∈ family G e A) :
    face r 1 4 2 3 ∈ family G e A := by
  have l := layout (G := G) e r ok
  obtain ⟨hz, ht⟩ := liftSees h s
  exact (owns e r 1 4 2 3).mpr (OrderFamily.add_patterns e h.crit h.conn h.sep h.cut h.ha h.hb
    l.nd l.part l.dis l.card h.alpha hz ht ((owns e r 1 1 2 3).mp start) ((h.agree _ _).mp ez))

theorem ordering (h : Context G e A B m) (ok : good r) (s : sees m r = true)
    (start : face r 1 1 2 3 ∈ family G e A) :
    face r 1 4 2 3 ∈ family G e A ∨
    (∃ u ∈ univ \ W r, ∃ v' ∈ univ \ W r, u ≠ v' ∧
      Census.bit m u r.z ≠ true ∧ Census.bit m v' r.t ≠ true) ∧
    ((∃ x ∈ univ \ W r,
        splitPred e A B r ((univ \ W r).erase x) {x} ∨
        splitPred e A B r {x} ((univ \ W r).erase x)) ∨
      freePred e A r) := by
  have l := layout (G := G) e r ok
  obtain ⟨hz, ht⟩ := liftSees h s
  rcases OrderFamily.add_ordering e h.crit h.conn h.sep h.cut h.ha h.hb
      l.nd l.part l.dis l.card h.alpha hz ht ((owns e r 1 1 2 3).mp start) with
    h4 | ⟨⟨u', v', hu', hv', hne, huz, hvt⟩, body⟩
  · exact .inl ((owns e r 1 4 2 3).mpr h4)
  right
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
  obtain ⟨v', hv, rfl⟩ := mem_image.mp hv'
  refine ⟨⟨u, hu, v', hv, fun eq => hne (congrArg _ eq),
    fun a => huz ((h.agree _ _).mp a), fun a => hvt ((h.agree _ _).mp a)⟩, ?_⟩
  rcases body with ⟨x', hx', hsp⟩ | ⟨hf1, hf2⟩
  · left
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
    have hE : (U e r).erase (v e x) = ((univ \ W r).erase x).image (v e) := by
      ext y
      simp only [U, mem_erase, mem_image]
      constructor
      · rintro ⟨ne, j, hj, rfl⟩
        exact ⟨j, ⟨fun eq => ne (congrArg _ eq), hj⟩, rfl⟩
      · rintro ⟨j, ⟨ne, hj⟩, rfl⟩
        exact ⟨(inj e).ne ne, j, hj, rfl⟩
    have hS : ({v e x} : Finset (Fin G.n)) = ({x} : Finset V).image (v e) := by simp
    rw [hE, hS] at hsp
    exact ⟨x, hx, hsp.imp liftSplit liftSplit⟩
  · right
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
    · exact (owns_pat e r _ _ (fun i => by simp [(inj e).eq_iff])).mpr
        (hf1 _ (mem_image_of_mem _ hx))
    · exact (owns_pat e r _ _ (fun i => by simp [(inj e).eq_iff])).mpr
        (hf2 _ _ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ((inj e).ne hxy))

#print axioms patterns
#print axioms ordering
end Section6Pilot.OrderIndex
