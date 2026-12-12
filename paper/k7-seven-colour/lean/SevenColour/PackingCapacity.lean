import SevenColour.PackingSamples

namespace SevenColour.Packing
open C21 C21.Graph Finset Opponents Matching
open scoped Classical

variable {G : Graph} {S X C V : Finset (Fin G.n)} {t : Fin G.n → Fin G.n}
  {M N : Finset (Pair G)} {e : Pair G}

/-- The shared endpoint of consecutive opponents would have a low edge
to a vertex in the cycle packing other than its two neighbours. -/
theorem Optimal.no_adjacent (p : Optimal G X M S t) (two : TwoTriangles G X)
    (sq : SquareBounds G) (m : e ∈ arcs t S) {a} (i : a ∈ S)
    (f : Opposite G e (a,t a)) (g : Opposite G e (t a,t (t a))) : False := by
  obtain ⟨u,n,rfl⟩ := mem_image.mp m
  have j := p.perm.next i
  have arc := (p.perm.edge _ i).1
  have next := (p.perm.edge _ j).1
  have bad (x y) (ys : y ∈ S) (xy : G.graph.Adj x y) (xb : x ≠ t a)
      (ya : y ≠ a) (yc : y ≠ t (t a)) (l : Across G x y a (t a))
      (r : Across G x y (t (t a)) (t a)) : False := by
    have cap := sq.2 x y a (t a) (t (t a)) (p.no_two i).symm xb ya yc xy arc next.symm l r
    have lo := two y (p.sub ys) _ l.2.1
    have low : Low G y (t a) := ⟨l.2.1,by rw [← triangles]; exact Nat.le_antisymm cap lo⟩
    rcases p.chordless ys j low with eq | eq
    · exact ya (p.perm.inj ys i eq)
    exact yc eq.symm
  rcases f.2.2.2 with l | l <;> rcases g.2.2.2 with r | r
  · exact l.2.2.1 r.1
  · exact bad u (t u) (p.perm.next n) f.2.1 f.1.2.1 f.1.2.2.1 g.1.2.2.2 l r
  · exact bad (t u) u n f.2.1.symm f.1.2.2.2 f.1.1 g.1.2.1
      ⟨l.2.1,l.1,l.2.2.2,l.2.2.1⟩ ⟨r.2.1,r.1,r.2.2.2,r.2.2.1⟩
  exact l.2.2.2 r.2.1

theorem separated_arcs (p : Permutes G S t) (inc : N ⊆ arcs t S)
    (avoid : ∀ a ∈ S, (a,t a) ∈ N → (t a,t (t a)) ∉ N) : DisjointPairs G N := by
  intro e m f n ne
  obtain ⟨a,i,rfl⟩ := mem_image.mp (inc m)
  obtain ⟨b,j,rfl⟩ := mem_image.mp (inc n)
  have ab : a ≠ b := by rintro rfl; exact ne rfl
  refine ⟨ab,?_,?_,fun eq => ab (p.inj i j eq)⟩
  · change a ≠ t b
    rintro rfl
    exact avoid b j n m
  · change t a ≠ b
    rintro rfl
    exact avoid a i m n

noncomputable def foes (G : Graph) (e : Pair G) (N : Finset (Pair G)) :=
  N.filter (Opposite G e)

theorem row (G : Graph) (e : Pair G) (N : Finset (Pair G)) :
    (∑ f ∈ N, charge G e f) = (foes G e N).card := by
  simp only [charge,foes,sum_boole,Nat.cast_id]

theorem rows (G : Graph) (M N : Finset (Pair G)) :
    cross G M N = ∑ e ∈ M, (foes G e N).card :=
  sum_congr rfl fun e _ => row G e N

theorem combine_foes (bound : OpponentBound G) (low : Low G e.1 e.2)
    (fixed : Fixed G N) (onN : On G N Vᶜ) (onM : On G M V)
    (dis : DisjointPairs G M) (all : ∀ f ∈ M, Opposite G e f) :
    (foes G e N).card + M.card ≤ 2 := by
  have onF : On G (foes G e N) Vᶜ := fun _ m => onN _ (mem_filter.mp m).1
  rw [← card_union_of_disjoint (separated onF onM disjoint_compl_left)]
  apply bound e low
  · have apart (f) (a : f ∈ foes G e N) (g) (b : g ∈ M) : Apart (G := G) f g := by
      have d := (show Disjoint Vᶜ V from disjoint_compl_left).mono (onF _ a) (onM _ b)
      have i := disjoint_left.mp d (mem_insert_self _ _)
      have j := disjoint_left.mp d (mem_insert_of_mem (mem_singleton_self _))
      simp only [Ends,mem_insert,mem_singleton,not_or] at i j
      exact ⟨i.1,i.2,j.1,j.2⟩
    intro f m g n ne
    rcases mem_union.mp m with a | a <;> rcases mem_union.mp n with b | b
    · exact fixed.dis f (mem_filter.mp a).1 g (mem_filter.mp b).1 ne
    · exact apart _ a _ b
    · exact apart_symm (apart _ b _ a)
    exact dis _ a _ b ne
  exact fun f m => (mem_union.mp m).elim (fun a => (mem_filter.mp a).2) (all f)

theorem Optimal.capacity (p : Optimal G X M S t) (two : TwoTriangles G X)
    (sq : SquareBounds G) (cv : Closed t V) (cc : Closed t C) (sep : Disjoint V C)
    (sub : V ∪ C ⊆ S) (N : Finset (Pair G)) (fixed : Fixed G N) (out : On G N (V ∪ C)ᶜ) :
    cross G (arcs t C) N + conflicts G (arcs t C) + cross G (arcs t C) (arcs t V) ≤ 2*C.card := by
  have cl : Closed t (V ∪ C) := fun v a => mem_union.mpr ((mem_union.mp a).imp (cv v) (cc v))
  have cap (e) (m : e ∈ arcs t C) :
      (foes G e N).card + (foes G e (arcs t (V ∪ C))).card ≤ 2 := by
    have a : e ∈ arcs t S := image_subset_image (subset_union_right.trans sub) m
    have low : Low G e.1 e.2 := by
      obtain ⟨v,i,rfl⟩ := mem_image.mp a
      exact p.perm.edge v i
    apply combine_foes sq.1 low fixed out (fun _ h => arcs_on cl _ (mem_filter.mp h).1)
    · apply separated_arcs p.perm ((filter_subset _ _).trans (image_subset_image sub))
      exact fun _ i f g => p.no_adjacent two sq a i (mem_filter.mp f).2 (mem_filter.mp g).2
    exact fun _ h => (mem_filter.mp h).2
  have b := sum_le_sum cap
  rw [sum_add_distrib,← rows,← rows,sum_const,smul_eq_mul,arcs_size] at b
  have dis := separated (arcs_on (G := G) cv) (arcs_on cc) sep
  rw [show arcs t (V ∪ C) = arcs t V ∪ arcs t C from image_union _ _,cross_right G _ dis,
    diagonal] at b
  omega

theorem fixed_row (sq : SquareBounds G) (p : Permutes G S t)
    (fixed : Fixed G M) (outside : On G M Sᶜ) (e) (a : e ∈ M) :
    2*(foes G e M).card + (foes G e (arcs t S)).card ≤ 4 := by
  let U := foes G e (arcs t S)
  let P (f : Pair G) := G.graph.Adj e.1 f.1
  have flip (v) (b : (v,t v) ∈ U) : P (v,t v) ↔ ¬ P (t v,t (t v)) := by
    have o : Opposite G e (v,t v) := (mem_filter.mp b).2
    rcases o.2.2.2 with l | l
    · exact iff_of_true l.1 l.2.2.1
    exact iff_of_false l.2.2.1 (not_not.mpr l.1)
  have bound (B : Finset (Pair G)) (s : B ⊆ U)
      (avoid : ∀ v ∈ S, (v,t v) ∈ B → (t v,t (t v)) ∉ B) :
      (foes G e M).card + B.card ≤ 2 := by
    have sub : B ⊆ arcs t S := s.trans (filter_subset _ _)
    exact combine_foes sq.1 (fixed.low _ a) fixed outside
      (fun _ m => arcs_on (G := G) (fun _ n => p.next n) _ (sub m))
      (separated_arcs p sub avoid) (fun _ m => (mem_filter.mp (s m)).2)
  have left := bound (U.filter P) (filter_subset _ _) (by
    intro v _ m n
    exact (flip v (mem_filter.mp m).1).mp (mem_filter.mp m).2 (mem_filter.mp n).2)
  have right := bound (U.filter (fun f => ¬ P f)) (filter_subset _ _) (by
    intro v _ m n
    exact (mem_filter.mp m).2 ((flip v (mem_filter.mp m).1).mpr (mem_filter.mp n).2))
  have total := card_union_le (U.filter P) (U.filter (fun f => ¬ P f))
  have eq : U.filter P ∪ U.filter (fun f => ¬ P f) = U := by
    ext f
    by_cases m : P f <;> simp [m]
  rw [eq] at total
  change _ + U.card ≤ 4
  omega

theorem fixed_count (sq : SquareBounds G) (p : Permutes G S t)
    (fixed : Fixed G M) (outside : On G M Sᶜ) :
    2*conflicts G M + cross G M (arcs t S) ≤ 4*M.card := by
  have bound := sum_le_sum (fixed_row sq p fixed outside)
  rw [sum_add_distrib,← mul_sum,← rows,diagonal,← rows,sum_const,smul_eq_mul] at bound
  omega

#print axioms Optimal.capacity
#print axioms fixed_count
end SevenColour.Packing
