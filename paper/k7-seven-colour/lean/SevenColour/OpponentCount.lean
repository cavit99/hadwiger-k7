import SevenColour.OpponentStages

namespace SevenColour.Opponents
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Triple Finset
open scoped Classical

variable {G : Graph} {e : Pair G} {T : Finset (Pair G)} {J L : SimpleGraph (Fin G.n)}
  {F : Finset (Fin G.n)}

theorem Situation.remains (s : Situation G e T J) (st : Stage G e T J L F) :
    heads G T ⊆ Fᶜ ∧ common G e.1 e.2 ⊆ (F ∪ heads G T)ᶜ := by
  have sub := st.past.roots (s.fan.labels s.three).2.2
  refine ⟨fun _ m => sub (mem_union_left _ m),?_⟩
  intro v m
  apply mem_compl.mpr
  intro a
  rcases mem_union.mp a with f | h
  · exact mem_compl.mp (sub (mem_union_right _ m)) f
  exact disjoint_left.mp s.fan.common_disjoint m (by rw [zone_eq]; exact mem_union_right _ h)

theorem Situation.point (s : Situation G e T J) (st : Stage G e T J L F)
    (w : Fin G.n) (high : ∀ v, v ≠ w → 9 ≤ G.deg v)
    (v) (mv : v ∈ (F ∪ heads G T)ᶜ) :
    8 ≤ (nbr L Fᶜ v).card + (nbr L (heads G T) v).card +
      (if v = w then 1 else 0) + (if v ∈ common G e.1 e.2 then 1 else 0) := by
  have vn := not_or.mp (mt mem_union.mpr (mem_compl.mp mv))
  obtain ⟨headsLive,comLive⟩ := s.remains st
  rcases st.history v mv with old | ⟨see,avoid⟩
  · have outside : v ∉ zone G e T := by
      rw [zone_eq]
      exact fun m => (mem_union.mp m).elim (fun a => vn.1 (st.past.survive.1 a)) vn.2
    have b := s.fan.paid s.fold outside
    have sub : nbr J (removed G e T)ᶜ v ⊆ nbr L Fᶜ v := by
      intro u m
      obtain ⟨a,adj⟩ := nbr_mem.mp m
      have uF := old u a adj
      exact nbr_mem.mpr ⟨uF,st.past.survive.2 _ vn.1 _ (mem_compl.mp uF) adj⟩
    have t : nbr J (heads G T) v ⊆ nbr L (heads G T) v := by
      intro u m
      obtain ⟨a,adj⟩ := nbr_mem.mp m
      exact nbr_mem.mpr ⟨a,st.past.survive.2 _ vn.1 _ (mem_compl.mp (headsLive a)) adj⟩
    have le := card_le_card sub
    have le' := card_le_card t
    have eight := s.facts.initial.eight v
    by_cases eq : v = w
    · rw [if_pos eq]
      omega
    have nine := high v eq
    omega
  have head : nbr L (heads G T) v = heads G T :=
    eq_of_subset_of_card_le (filter_subset _ _) (card_le_card (fun u m => nbr_mem.mpr ⟨m,see u m⟩))
  rw [head,s.fan.split.2.1,s.three]
  by_cases root : v ∈ common G e.1 e.2
  · rw [if_pos root]
    have four : 4 ≤ (nbr L Fᶜ v).card := by
      by_contra! few
      have sub : heads G T ⊆ nbr L Fᶜ v := fun u m => nbr_mem.mpr ⟨headsLive m,see u m⟩
      have eq := eq_of_subset_of_card_le sub (by rw [s.fan.split.2.1,s.three]; omega)
      have whole := whole_after st.past (show heads G T ⊆ roots G e T from subset_union_left) s.whole
      have all : (F ∪ heads G T)ᶜ ⊆ {v} := by
        apply whole _ (singleton_subset_iff.mpr mv) (singleton_nonempty _)
        intro x m y n xy
        obtain rfl := mem_singleton.mp m
        have yn := not_or.mp (mt mem_union.mpr (mem_compl.mp n))
        have a : y ∈ nbr L Fᶜ x := nbr_mem.mpr ⟨mem_compl.mpr yn.1,xy⟩
        exact (yn.2 (eq.symm ▸ a)).elim
      have absurd := card_le_card (comLive.trans all)
      rw [s.fan.low.2,card_singleton] at absurd
      omega
    omega
  have five : 5 ≤ (nbr L Fᶜ v).card := by
    by_contra! few
    apply avoid {v} _ (mem_singleton_self _)
    refine ⟨singleton_nonempty _,singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_compl.mpr vn.1,fun m => (mem_union.mp m).elim vn.2 root⟩),?_⟩
    apply le_trans _ (show (nbr L Fᶜ v).card ≤ 4 by omega)
    apply card_le_card
    intro u m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    obtain ⟨_,x,t,adj⟩ := (mem_vertexBoundary _ _ _).mp a
    rw [mem_singleton.mp t] at adj
    exact nbr_mem.mpr ⟨mem_compl.mpr b,adj⟩
  omega

#print axioms Situation.point

theorem triangle_edges (H : Graph) (M : Finset (Fin H.n)) (three : M.card = 3)
    (cl : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → H.graph.Adj x y) : 3 ≤ (restrictTo H M).edges := by
  let K := restrictTo H M
  have point (x) (m : x ∈ M) : 2 ≤ K.deg x := by
    have sub : M.erase x ⊆ K.neighbours x := by
      intro y a
      obtain ⟨ne,n⟩ := mem_erase.mp a
      exact (mem_neighbours _ _ _).mpr ⟨cl x m y n ne.symm,m,n⟩
    have b := card_le_card sub
    rw [card_erase_of_mem m,three,card_neighbours] at b
    exact b
  have all (P : Graph) : (∑ v, P.deg v) = 2 * P.edges := P.graph.sum_degrees_eq_twice_card_edges
  have hand := all K
  rw [← sum_add_sum_compl M] at hand
  have low := sum_le_sum point
  rw [sum_const,smul_eq_mul,three] at low
  change 3 ≤ K.edges
  omega

theorem Situation.total (s : Situation G e T J) (st : Stage G e T J L F) :
    4 * Fᶜ.card ≤ (restrictTo ⟨G.n,L⟩ Fᶜ).edges + 10 := by
  rcases st.base with b | cl
  · exact b
  let M := heads G T
  let U := (F ∪ M)ᶜ
  let H := Graph.mk G.n L
  have three : M.card = 3 := s.fan.split.2.1.trans s.three
  have sub : M ⊆ Fᶜ := (s.remains st).1
  have cov : U ∪ M = Fᶜ := by
    have eq : U = Fᶜ \ M := by ext; simp [U]
    rw [eq,sdiff_union_of_subset sub]
  have dis : Disjoint U M := disjoint_left.mpr fun _ m n => mem_compl.mp m (mem_union_right _ n)
  obtain ⟨w,high⟩ := s.facts.initial.high
  have pt (v) (m : v ∈ U) : 8 ≤
      (nbr L U v).card + 2 * (nbr L M v).card +
      (if v = w then 1 else 0) + (if v ∈ common G e.1 e.2 then 1 else 0) := by
    have b := s.point st w high v m
    have split : nbr L Fᶜ v = nbr L U v ∪ nbr L M v := by
      rw [← cov]
      exact filter_union _ _ _
    have sep : Disjoint (nbr L U v) (nbr L M v) := dis.mono (filter_subset _ _) (filter_subset _ _)
    rw [split,card_union_of_disjoint sep] at b
    unfold M at b ⊢
    omega
  have paid := sum_le_sum pt
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    swap_count L U M,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id] at paid
  have one : (U.filter (· = w)).card ≤ 1 :=
    card_le_one.mpr fun x m y n => (mem_filter.mp m).2.trans (mem_filter.mp n).2.symm
  have two : (U.filter (· ∈ common G e.1 e.2)).card ≤ 2 :=
    (card_le_card (show U.filter (· ∈ common G e.1 e.2) ⊆ common G e.1 e.2 from
      fun _ m => (mem_filter.mp m).2)).trans s.fan.low.2.le
  have arith (u a b c d : ℕ) (p : u * 8 ≤ a + 2*b + c + d) (x : c ≤ 1) (y : d ≤ 2) :
      -3 ≤ (a : ℤ) + 2*b - 8*u := by omega
  have den : -3 ≤ twiceDensity L U M := arith _ _ _ _ _ paid one two
  rw [density_restrict H U M dis,density] at den
  have count := edge_partition H dis
  have eq := card_union_of_disjoint dis
  rw [cov,three] at eq
  rw [cov] at count den
  have tri := triangle_edges H M three cl
  change 4 * Fᶜ.card ≤ (restrictTo H Fᶜ).edges + 10
  omega

#print axioms Situation.total
end SevenColour.Opponents
