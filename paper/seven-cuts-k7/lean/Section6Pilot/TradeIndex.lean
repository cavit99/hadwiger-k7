import Section6Pilot.TradeFamily
import Section6Pilot.IndexBasicInit
import PaperFour.CriticalSixTwoPairDesignatedSpareCount
import PaperFour.TwoPairRainbowFromDistinctSpareChoices

namespace Section6Pilot.TradeIndex
open C21 C21.Graph Finset Family Trade IndexBasic Section6Pilot.Membership
open scoped Classical

structure Frame where
  p : V
  q : V
  z : V
  t : V
  deriving DecidableEq

variable {G : Graph} {T A B : Finset (Fin G.n)} {m : Nat} (e : V ≃ ↥T)
def v (i : V) : Fin G.n := e i
theorem inj : Function.Injective (v (G := G) e) := fun _ _ h => e.injective (Subtype.ext h)

variable (r : Frame)
def W : Finset V := {r.p,r.q,r.z,r.t}
def U := (univ \ W r).image (v (G := G) e)
def face (a b c d : C) := blocks (pattern r.p r.q r.z r.t (fun _ => 0) a b c d)
def good := [r.p,r.q,r.z,r.t].Nodup ∧ (univ \ W r).card = 3
instance : Decidable (good r) := by unfold good; infer_instance

structure Layout : Prop where
  nd : [v e r.p,v e r.q,v e r.z,v e r.t].Nodup
  part : T = U (G := G) e r ∪ {v e r.p,v e r.q,v e r.z,v e r.t}
  dis : Disjoint (U (G := G) e r) {v e r.p,v e r.q,v e r.z,v e r.t}
  card : (U (G := G) e r).card = 3

theorem layout (h : good r) : Layout (G := G) e r := by
  have im : univ.image (v (G := G) e) = T := by
    ext x
    simp only [mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have w : (W r).image (v (G := G) e) = {v e r.p,v e r.q,v e r.z,v e r.t} := by
    simp [W]
  refine ⟨h.1.map (inj e),?_,?_,(card_image_of_injective _ (inj e)).trans h.2⟩
  · rw [← w,U,← image_union,sdiff_union_of_subset (subset_univ _),im]
  · rw [← w,U]
    exact disjoint_left.mpr fun _ hx hy => by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,he⟩ := mem_image.mp hy
      exact (mem_sdiff.mp hi).2 ((inj e he) ▸ hj)

theorem owns (a b c d : C) :
    face r a b c d ∈ family G e A ↔
    Own G e A (pattern (v e r.p) (v e r.q) (v e r.z) (v e r.t) (fun _ => 0) a b c d) := by
  have eq : (fun i => pattern (v (G := G) e r.p) (v e r.q) (v e r.z) (v e r.t)
      (fun _ => 0) a b c d (v e i)) = pattern r.p r.q r.z r.t (fun _ => 0) a b c d := by
    funext i
    simp only [pattern,(inj e).eq_iff]
  unfold Own face
  exact iff_of_eq (congrArg (fun w => blocks w ∈ family G e A) eq.symm)

structure Context (G : Graph) {T : Finset (Fin G.n)} (e : V ≃ ↥T)
    (A B : Finset (Fin G.n)) (m : Nat) : Prop where
  agree : Realizes G e m
  crit : SevenColour.CriticalAt 6 G
  conn : KConnected 7 G
  sep : G.Separated A B
  cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B
  ha : A.Nonempty
  hb : B.Nonempty
  alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3

variable {e r}
theorem Context.flip (h : Context G e A B m) : Context G e B A m :=
  ⟨h.agree,h.crit,h.conn,⟨h.sep.1.symm,fun x hx y hy a => h.sep.2 y hy x hx a.symm⟩,
    fun x => (h.cut x).trans and_comm,h.hb,h.ha,h.alpha⟩

def sees (m : Nat) (r : Frame) :=
  (Census.bit m r.p r.z || Census.bit m r.q r.z) &&
  (Census.bit m r.p r.t || Census.bit m r.q r.t)

abbrev J : Finset C := {3,4,5}
noncomputable def free (G : Graph) (D : Finset (Fin G.n)) (f : Fin G.n → C)
    (a : C) (x y : Fin G.n) :=
  J.filter fun i => ¬ Within G.graph (fun w => w ∈ D ∧ (f w = a ∨ f w = i)) x y

theorem count (h : Context G e A B m) (l : Layout (G := G) e r) (s : sees m r = true)
    {f : Fin G.n → C} (hf : Proper G (A ∪ T) f) (hu : ∀ u ∈ U e r, f u = 0)
    (hp : f (v e r.p) = 1) (hq : f (v e r.q) = 1)
    (hz : f (v e r.z) = 2) (ht : f (v e r.t) = 2) :
    2 ≤ (free G (A ∪ T) f 1 (v e r.p) (v e r.q)).card := by
  simp only [sees,Bool.and_eq_true,Bool.or_eq_true,h.agree _ _] at s
  have ct : T.card = 7 := by simpa using (Fintype.card_congr e).symm
  exact PaperFour.CriticalSixTwoPairDesignatedSpareCount.critical_six_two_pair_designated_spare_count
    G T A B _ _ _ _ _ f h.crit h.conn h.sep h.cut h.ha h.hb ct l.nd l.part l.dis l.card
    h.alpha hf hu hp hq hz ht s.1 s.2

theorem ofFree (l : Layout (G := G) e r)
    {f : Fin G.n → C} (hf : Proper G (A ∪ T) f) (hu : ∀ u ∈ U e r, f u = 0)
    (hp : f (v e r.p) = 1) (hq : f (v e r.q) = 1)
    (hz : f (v e r.z) = 2) (ht : f (v e r.t) = 2)
    {i : C} (hi : i ∈ free G (A ∪ T) f 1 (v e r.p) (v e r.q)) :
    face r 1 3 2 2 ∈ family G e A := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  let D := A ∪ T
  let Q := D.filter fun x => f x ≠ 1 ∧ f x ≠ i
  let P := fun x => x ∈ D ∧ (f x = 1 ∨ f x = i)
  have sub (x) : x ∈ D \ Q ↔ P x := by simp [P,Q]; tauto
  obtain ⟨X,hx,mem,pr,_,closed⟩ := PaperFour.ReachBlock.reach_block G P (v e r.q)
    ⟨mem_union_right _ (e r.q).property,.inl hq⟩
  obtain ⟨g,hg,onX,offX,fix⟩ := PaperFour.IntervalSwap.interval_swap G D X Q f 1 i
    (fun x h' => (sub x).mpr (pr x h'))
    (fun x h' y hy a => closed x h' y a ((sub y).mp hy))
    (fun _ h' => (mem_filter.mp h').2) hf
  let σ := Equiv.swap i (3 : C)
  have col : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ (0 : C) ≠ i ∧ (2 : C) ≠ i :=
    (by decide : ∀ k ∈ J, Equiv.swap k (3 : C) 0 = 0 ∧ Equiv.swap k (3 : C) 1 = 1 ∧
      Equiv.swap k (3 : C) 2 = 2 ∧ (0 : C) ≠ k ∧ (2 : C) ≠ k) i hi
  apply (owns e r _ _ _ _).mpr
  apply (pattern_iff e l.nd l.part l.dis _ _ _ _ _).mpr
  refine ⟨σ ∘ g,fun x a y b c => σ.injective.ne (hg x a y b c),?_,?_,?_,?_,?_⟩
  · intro u u'
    rw [Function.comp_apply,fix u (by rw [hu u u']; decide) (by rw [hu u u']; exact col.2.2.2.1),hu u u']
    exact col.1
  · rw [Function.comp_apply,offX _ (fun ha => hn ((mem _).mp ha).reverse),hp]
    exact col.2.1
  · rw [Function.comp_apply,onX _ hx,hq,Equiv.swap_apply_left]
    exact Equiv.swap_apply_left _ _
  · rw [Function.comp_apply,fix _ (by rw [hz]; decide) (by rw [hz]; exact col.2.2.2.2),hz]
    exact col.2.2.1
  · rw [Function.comp_apply,fix _ (by rw [ht]; decide) (by rw [ht]; exact col.2.2.2.2),ht]
    exact col.2.2.1

theorem forced (h : Context G e A B m) (ok : good r) (s : sees m r = true)
    (start : face r 1 1 2 2 ∈ family G e A) : face r 1 3 2 2 ∈ family G e A := by
  have l := layout (G := G) e r ok
  obtain ⟨f,hf,hu,hp,hq,hz,ht⟩ :=
    (pattern_iff e l.nd l.part l.dis _ _ _ _ _).mp ((owns e r _ _ _ _).mp start)
  have n := count h l s hf hu hp hq hz ht
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) n)
  exact ofFree l hf hu hp hq hz ht hi

theorem literal {ps : List Partition} {a b : Set Partition} {aux : Nat → Prop}
    (rev : Bool) (i : Nat) (p : Partition) (hi : i < ps.length) (eq : ps[i] = p) :
    assign ps a b aux ((if rev then ps.length else 0) + i + 1) ↔ p ∈ (if rev then b else a) := by
  subst p
  cases rev
  · simpa using (Membership.left (a := a) (b := b) (aux := aux) i hi)
  · exact Membership.right i hi

#print axioms forced
end Section6Pilot.TradeIndex
