import SevenColour.Stars

/-! The exact two local tests and the last inequality in Part VII. -/
namespace SevenColour
open C21 C21.Graph
variable {G : Graph}

noncomputable abbrev common (G : Graph) (u v : Fin G.n) :=
  G.neighbours u ∩ G.neighbours v

theorem triangles (G : Graph) (u v : Fin G.n) :
    G.trianglesOn u v = (common G u v).card := by
  classical
  unfold trianglesOn
  congr 1
  ext z
  simp [common, mem_neighbours]

def Low (G : Graph) (u v : Fin G.n) := G.graph.Adj u v ∧ (common G u v).card = 2

/-- Members of E in the finite test. -/
def Outside (G : Graph) (u b v c x : Fin G.n) :=
  G.graph.Adj u x ∧ x ≠ b ∧ x ≠ v ∧ x ≠ c

/-- The predicate checked on degree-two neighbours in check_senders.py. -/
def Eligible (G : Graph) (u b : Fin G.n) : Prop :=
  Low G u b ∧ ∀ v c, v ≠ c → common G u b = {v,c} →
    G.graph.Adj v c ∧ (3 ≤ (common G u v).card →
      (∃ d a, Outside G u b v c d ∧ Outside G u b v c a ∧
        G.graph.Adj v d ∧ ¬G.graph.Adj v a ∧ d ≠ a ∧ ¬G.graph.Adj d a) ∧
      (∃ i j, Outside G u b v c i ∧ Outside G u b v c j ∧
        ¬G.graph.Adj v i ∧ ¬G.graph.Adj c i ∧ ¬G.graph.Adj v j ∧ ¬G.graph.Adj c j ∧
        i ≠ j ∧ ¬G.graph.Adj i j))

private theorem pair_at {n : ℕ} {S : Finset (Fin n)} {v : Fin n}
    (size : S.card = 2) (inside : v ∈ S) : ∃ c, v ≠ c ∧ S = {v,c} := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < (S.erase v).card by
    rw [Finset.card_erase_of_mem inside,size]; decide)
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hc
  refine ⟨c,ne.symm,(Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact Finset.insert_subset inside (Finset.singleton_subset_iff.mpr mem)
  · simp [size,Ne.symm ne]

private theorem absent {u b v c x : Fin G.n} (pair : common G u b = {v,c})
    (hx : Outside G u b v c x) : ¬ G.graph.Adj b x := by
  intro edge
  have h : x ∈ common G u b := Finset.mem_inter.mpr
    ⟨(G.mem_neighbours _ _).mpr hx.1,(G.mem_neighbours _ _).mpr edge⟩
  rw [pair] at h
  simp [hx.2.2.1,hx.2.2.2] at h

private theorem independent3 {a b c : Fin G.n} (ab : ¬ G.graph.Adj a b)
    (ac : ¬ G.graph.Adj a c) (bc : ¬ G.graph.Adj b c) : Independent G {a,b,c} := by
  intro x hx y hy xy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact xy.ne rfl
  · exact ab xy
  · exact ac xy
  · exact ab xy.symm
  · exact xy.ne rfl
  · exact bc xy
  · exact ac xy.symm
  · exact bc xy.symm
  · exact xy.ne rfl

theorem independent_senders (crit : CriticalAt 7 G) {u v b : Fin G.n}
    (du : G.deg u = 9) (dv : G.deg v = 9) (eu : Eligible G u b) (ev : Eligible G v b)
    (notlow : ¬ Low G u v) : ¬ G.graph.Adj u v := by
  intro uv
  obtain ⟨c,vc,pu⟩ := pair_at eu.1.2 (v := v) (Finset.mem_inter.mpr
    ⟨(G.mem_neighbours _ _).mpr uv,(G.mem_neighbours _ _).mpr ev.1.1.symm⟩)
  have hc : c ∈ common G u b := by rw [pu]; simp
  obtain ⟨uc,bc⟩ := Finset.mem_inter.mp hc
  have uc' := (G.mem_neighbours _ _).mp uc
  have bc' := (G.mem_neighbours _ _).mp bc
  obtain ⟨vc',left⟩ := eu.2 v c vc pu
  have pv : common G v b = {u,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff,common,mem_neighbours,uv.symm,eu.1.1.symm,vc',bc']
    · rw [ev.1.2]; simp [uc'.ne]
  have high : 3 ≤ (common G u v).card := by
    have sub : ({b,c} : Finset _) ⊆ common G u v := by
      simp [Finset.insert_subset_iff,common,mem_neighbours,eu.1.1,ev.1.1,uc',vc']
    have h := Finset.card_le_card sub
    rw [Finset.card_pair bc'.ne] at h
    have ne : (common G u v).card ≠ 2 := fun e => notlow ⟨uv,e⟩
    omega
  have rev : 3 ≤ (common G v u).card := by rwa [common,Finset.inter_comm]
  obtain ⟨d,a,hd,ha,vd,_,da,da'⟩ := (left high).1
  obtain ⟨i,j,hi,hj,ui,ci,uj,cj,ij,ij'⟩ := ((ev.2 u c uc'.ne pv).2 rev).2
  have ib := independent3 (absent pu hd) (absent pu ha) da'
  apply two_stars crit uv du dv {b,d,a} {c,i,j} _ _ _ _ ib (independent3 ci cj ij')
  · rw [Finset.disjoint_left]
    intro x hx hx'
    have xu : G.graph.Adj u x := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact eu.1.1
      · exact hd.1
      · exact ha.1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact ib b (by simp) _ hx bc'
    · exact ui xu
    · exact uj xu
  · have sub : ({b,d} : Finset _) ⊆ ({b,d,a} ∩ G.neighbours v) := by
      simp [Finset.insert_subset_iff,mem_neighbours,ev.1.1,vd]
    simpa [Ne.symm hd.2.1] using Finset.card_le_card sub
  · simp [Ne.symm hd.2.1, Ne.symm ha.2.1, da]
  · simp [Ne.symm hi.2.2.2,Ne.symm hj.2.2.2,ij]
  · simp [Finset.insert_subset_iff,mem_neighbours,eu.1.1,ev.1.1.ne.symm,hd.1,ha.1,hd.2.2.1,ha.2.2.1]
  · simp [Finset.insert_subset_iff,mem_neighbours,vc',uc'.ne.symm,hi.1,hj.1,hi.2.2.1,hj.2.2.1]


/-- The usable part of the finite lemma. -/
def ThreeChoices (G : Graph) (X : Finset (Fin G.n)) : Prop :=
  ∀ u ∈ X, ∃ T : Finset (Fin G.n), T.card = 3 ∧ ∀ b ∈ T, Eligible G u b

def LowIndependent (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ Low G u v

noncomputable def lowNeighbours (G : Graph) (A : Finset (Fin G.n)) : Finset (Fin G.n) := by
  classical exact Finset.univ.filter (fun b => ∃ u ∈ A, Low G u b)

noncomputable def excess (G : Graph) := ∑ b : Fin G.n, (G.deg b - 10)

/-- A slightly stronger integer form of the incidence inequality. -/
theorem incidence (crit : CriticalAt 7 G) {X A : Finset (Fin G.n)}
    (nine : ∀ u ∈ X, G.deg u = 9) (choices : ThreeChoices G X)
    (sub : A ⊆ X) (ind : LowIndependent G A) :
    let B := lowNeighbours G A
    3 * A.card ≤ 3 * B.card + (B \ X).card + excess G := by
  classical
  intro B
  have pick (u : Fin G.n) : ∃ T : Finset (Fin G.n), u ∈ A →
      T.card = 3 ∧ ∀ b ∈ T, Eligible G u b := by
    by_cases h : u ∈ A
    · obtain ⟨T,good⟩ := choices u (sub h)
      exact ⟨T,fun _ => good⟩
    exact ⟨∅,fun a => (h a).elim⟩
  choose T good using pick
  have recv (u) (hu : u ∈ A) : T u ⊆ B := by
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,((good u hu).2 b hb).1⟩
  let S (b) := A.filter (fun u => b ∈ T u)
  have double : (∑ b ∈ B, (S b).card) = 3 * A.card := by
    calc
      _ = ∑ b ∈ B, ∑ u ∈ A, if b ∈ T u then 1 else 0 := by simp [S]
      _ = ∑ u ∈ A, ∑ b ∈ B, if b ∈ T u then 1 else 0 := Finset.sum_comm
      _ = ∑ _u ∈ A, (3 : ℕ) := by
        apply Finset.sum_congr rfl
        intro u hu
        have h : B.filter (fun b => b ∈ T u) = T u := by
          ext b
          exact Finset.mem_filter.trans (and_iff_right_of_imp (fun hb => recv u hu hb))
        simp only [Finset.sum_boole,h,(good u hu).1,Nat.cast_id]
      _ = _ := by simp [Nat.mul_comm]
  have bound (b) : (S b).card ≤ 3 + (if b ∉ X then 1 else 0) + (G.deg b - 10) := by
    rcases (S b).eq_empty_or_nonempty with h | h
    · simp [h]
    have el (u) (hu : u ∈ S b) : u ∈ A ∧ Eligible G u b := by
      obtain ⟨a,t⟩ := Finset.mem_filter.mp hu
      exact ⟨a,(good u a).2 b t⟩
    have within : S b ⊆ G.neighbours b := by
      intro u hu
      exact (G.mem_neighbours _ _).mpr (el u hu).2.1.1.symm
    have si : Independent G (S b) := by
      intro u hu v hv
      obtain ⟨au,eu⟩ := el u hu
      obtain ⟨av,ev⟩ := el v hv
      exact independent_senders crit (nine u (sub au)) (nine v (sub av)) eu ev (ind u au v av)
    have d := dirac crit b _ within si h
    by_cases bx : b ∈ X
    · rw [nine b bx] at d
      omega
    · simp only [if_pos bx]; omega
  have total := Finset.sum_le_sum (s := B) (fun b _ => bound b)
  have filt : B.filter (fun b => b ∉ X) = B \ X := by ext; simp
  have extra : (∑ b ∈ B, (G.deg b - 10)) ≤ excess G :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [double,Finset.sum_add_distrib,Finset.sum_add_distrib] at total
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_boole,Nat.cast_id,filt,Nat.mul_comm B.card 3] at total
  omega

theorem no_barrier (crit : CriticalAt 7 G) {X A : Finset (Fin G.n)}
    (nine : ∀ u ∈ X, G.deg u = 9) (choices : ThreeChoices G X)
    (sub : A ⊆ X) (ind : LowIndependent G A)
    (large : let B := lowNeighbours G A
             (B ∩ X).card + 2 * (B \ X).card + excess G + 16 ≤ A.card) : False := by
  let B := lowNeighbours G A
  have size : (B \ X).card + (B ∩ X).card = B.card := by
    rw [Finset.card_sdiff_add_card_inter]
  have upper := incidence crit nine choices sub ind
  change 3 * A.card ≤ 3 * B.card + (B \ X).card + excess G at upper
  change (B ∩ X).card + 2 * (B \ X).card + excess G + 16 ≤ A.card at large
  omega

end SevenColour
