module

public import Paper2.ExtLinkages.SeparatorCover
import GraphMinor.Menger.SimpleGraph

/-! The fan packing alternative of Liu–Thomas, Theorem 3.5 (arXiv:1407.4428).
The terminal separator argument applies to finite simple graphs directly. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V} {X Y : Set V}

namespace TerminalSeparation

private theorem walk_hits (s : TerminalSeparation G X Y) {u v : V} (p : G.Walk u v)
    (hu : u ∈ s.left) (hv : v ∈ s.right) : ∃ x ∈ p.support, x ∈ s.boundary := by
  induction p with
  | nil => exact ⟨_, by simp, hu, hv⟩
  | @cons u w _ h p ih =>
    by_cases hur : u ∈ s.right
    · exact ⟨u, Walk.start_mem_support _, hu, hur⟩
    have hw : w ∈ s.left := by
      by_contra hn
      have hwr : w ∈ s.right := (show w ∈ s.left ∪ s.right from s.covers ▸ mem_univ w).resolve_left hn
      exact s.noEdge ⟨hu, hur⟩ ⟨hwr, hn⟩ h
    obtain ⟨x, hx, hxs⟩ := ih hw hv
    exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩

private theorem exists_of_hitting (S : Set V)
    (hS : ∀ P : PathFromTo G X Y, ∃ x ∈ P.walk.support, x ∈ S) :
    ∃ s : TerminalSeparation G X Y, s.boundary ⊆ S := by
  let L : Set V := {v | ∃ u ∈ X, ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ S}
  have hstep {u v : V} (hu : u ∈ L) (hv : v ∉ S) (h : G.Adj u v) : v ∈ L := by
    obtain ⟨a, ha, p, hp⟩ := hu
    refine ⟨a, ha, p.concat h, ?_⟩
    intro x hx
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (hp x) (fun h => h ▸ hv)
  let s : TerminalSeparation G X Y := {
    left := L ∪ S
    right := Lᶜ
    covers := by ext v; simp; tauto
    noEdge := by
      intro u v hu hv h
      exact hv.1 (hstep (by simpa using hu.2) (fun h => hv.2 (Or.inr h)) h)
    source := by
      intro u hu
      by_cases h : u ∈ S
      · exact Or.inr h
      · refine Or.inl ⟨u, hu, .nil, ?_⟩
        simpa using h
    sink := by
      classical
      intro v hv h
      obtain ⟨u, hu, p, hp⟩ := h
      obtain ⟨x, hx, hxs⟩ := hS ⟨u, v, p.toPath, p.toPath.property, hu, hv⟩
      exact hp x (p.support_toPath_subset_support hx) hxs }
  exact ⟨s, fun _ hx => hx.1.resolve_left hx.2⟩

private theorem paths_or_separation [Finite V] (k : ℕ) :
    HasDisjointPaths G X Y k ∨ ∃ s : TerminalSeparation G X Y, s.rank < k := by
  classical
  by_cases h : ∀ s : TerminalSeparation G X Y, k ≤ s.rank
  · left
    apply GraphMinor.Menger.exists_disjointPaths G X Y ‹Finite V› k
    intro S hS
    obtain ⟨s, hs⟩ := exists_of_hitting S hS
    exact (h s).trans (ncard_le_ncard hs)
  · push Not at h
    exact Or.inr h

end TerminalSeparation

/-- A fan consists of paths from a common centre to distinct vertices of
the sink, meeting only at the centre. -/
structure Fan {V : Type} (G : SimpleGraph V) (X Y : Set V) (d : ℕ) where
  centre : V
  tip : Fin d → V
  arm : ∀ i, G.Walk centre (tip i)
  isPath : ∀ i, (arm i).IsPath
  nontrivial : ∀ i, ¬ (arm i).Nil
  centre_mem : centre ∈ X
  tip_mem : ∀ i, tip i ∈ Y
  disjoint : Pairwise fun i j ↦ Disjoint
    {v | v ∈ (arm i).support.tail} {v | v ∈ (arm j).support.tail}

namespace Fan

def vertices {d : ℕ} (F : Fan G X Y d) : Set V :=
  {F.centre} ∪ {v | ∃ i, v ∈ (F.arm i).support}

end Fan

private def supportsDisjoint {ι : Type} (R : ι → PathFromTo G X Y) : Prop :=
  Pairwise fun i j ↦ Disjoint {v | v ∈ (R i).walk.support} {v | v ∈ (R j).walk.support}

private theorem card_of_path_hits {ι : Type} [Finite ι] [Finite V] {C : Set V}
    {R : ι → PathFromTo G X Y} (hR : supportsDisjoint R)
    (hit : ∀ i, ∃ v ∈ (R i).walk.support, v ∈ C) : Nat.card ι ≤ C.ncard := by
  classical
  choose f hf hC using hit
  have hi : Function.Injective f := by
    intro i j h
    by_contra hn
    exact (Set.disjoint_left.mp (hR hn) (hf i) (h ▸ hf j)).elim
  rw [← ncard_range_of_injective hi]
  exact ncard_le_ncard (range_subset_iff.mpr hC)

private theorem indexedRouting [Finite V] {ι : Type} [Fintype ι] (a : ι ↪ V)
    (h : HasDisjointPaths G (range a) Y (Fintype.card ι)) :
    ∃ R : ι → PathFromTo G (range a) Y, supportsDisjoint R ∧ ∀ i, (R i).first = a i := by
  classical
  obtain ⟨P, hP⟩ := h
  let f (i : Fin (Fintype.card ι)) : range a := ⟨(P i).first, (P i).first_mem⟩
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    have hv : (P i).first = (P j).first := congrArg Subtype.val he
    have hs : (P i).first ∈ (P j).walk.support := hv.symm ▸ Walk.start_mem_support (P j).walk
    exact Set.disjoint_left.mp (hP hn) (Walk.start_mem_support (P i).walk) hs
  let e := Equiv.ofInjective a a.injective
  have hcard : Fintype.card (Fin (Fintype.card ι)) = Fintype.card (range a) :=
    (Fintype.card_fin _).trans (Fintype.card_congr e)
  let b := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hcard⟩)
  have eq (i : ι) : f (b.symm (e i)) = e i := b.apply_symm_apply _
  exact ⟨fun i => P (b.symm (e i)), fun _ _ h => hP (b.symm.injective.ne (e.injective.ne h)),
    fun i => congrArg Subtype.val (eq i)⟩

private structure Stars (G : SimpleGraph V) (X : Set V) (n d : ℕ) where
  mark : (Fin n × Fin (d + 1)) ↪ V
  centre_mem : ∀ i, mark (i, 0) ∈ X
  edge : ∀ (i : Fin n) (j : Fin d), G.Adj (mark (i, 0)) (mark (i, j.succ))

private def Packed (G : SimpleGraph V) (X Y : Set V) (n d : ℕ) : Prop :=
  ∃ S : Stars G X n d, HasDisjointPaths G (range S.mark) Y (n * (d + 1))

private theorem packed_zero (d : ℕ) : Packed G X Y 0 d := by
  let S : Stars G X 0 d := ⟨⟨fun i => i.1.elim0, fun i => i.1.elim0⟩,
    fun i => i.elim0, fun i => i.elim0⟩
  exact ⟨S, by simp only [zero_mul]; exact ⟨fun i => i.elim0, fun i => i.elim0⟩⟩

private theorem Stars.toFans [Finite V] {n d : ℕ} {S : Stars G X n d}
    (h : HasDisjointPaths G (range S.mark) Y (n * (d + 1))) (hXY : Disjoint X Y) :
    ∃ F : Fin n → Fan G X Y (d + 1), Pairwise fun i j ↦ Disjoint (F i).vertices (F j).vertices := by
  have hcard : Fintype.card (Fin n × Fin (d + 1)) = n * (d + 1) := by simp
  obtain ⟨R, hR, hfirst⟩ := indexedRouting S.mark (hcard ▸ h)
  let p (i : Fin n) (j : Fin (d + 1)) : G.Walk (S.mark (i, j)) (R (i, j)).last :=
    (R (i, j)).walk.copy (hfirst _) rfl
  have hsupp (i : Fin n) (j : Fin (d + 1)) : (p i j).support = (R (i, j)).walk.support := by
    simp [p]
  have hp (i : Fin n) (j : Fin (d + 1)) : (p i j).IsPath := by
    simpa [p] using (R (i, j)).isPath
  have hmiss (i : Fin n) (j : Fin d) : S.mark (i, 0) ∉ (p i j.succ).support := by
    intro hm
    have he : (i, (0 : Fin (d + 1))) ≠ (i, j.succ) :=
      fun h => j.succ_ne_zero (congrArg Prod.snd h).symm
    exact (Set.disjoint_left.mp (hR he) (hsupp i 0 ▸ Walk.start_mem_support (p i 0))
      (hsupp i j.succ ▸ hm)).elim
  let arm (i : Fin n) (j : Fin (d + 1)) : G.Walk (S.mark (i, 0)) (R (i, j)).last :=
    Fin.cases (p i 0) (fun j => (p i j.succ).cons (S.edge i j)) j
  have arm_support (i : Fin n) (j : Fin (d + 1)) :
      (arm i j).support.tail ⊆ (R (i, j)).walk.support := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [arm, Fin.cases_zero, ← hsupp] using List.tail_subset (p i 0).support
    · simpa only [arm, Fin.cases_succ, Walk.support_cons, List.tail_cons, hsupp] using
        (List.Subset.refl (R (i, j.succ)).walk.support)
  let F (i : Fin n) : Fan G X Y (d + 1) := {
    centre := S.mark (i, 0)
    tip := fun j => (R (i, j)).last
    arm := arm i
    isPath := fun j => Fin.cases (hp i 0) (fun j => (hp i j.succ).cons (hmiss i j)) j
    nontrivial := fun j => Walk.not_nil_of_ne (fun hv =>
      Set.disjoint_left.mp hXY (S.centre_mem i) (hv ▸ (R (i, j)).last_mem))
    centre_mem := S.centre_mem i
    tip_mem := fun j => (R (i, j)).last_mem
    disjoint := by
      intro j k hjk
      refine Set.disjoint_left.mpr (fun {v} hx hy => Set.disjoint_left.mp
        (hR (fun h => hjk (congrArg Prod.snd h))) (arm_support i j hx) (arm_support i k hy)) }
  have cover (i : Fin n) : (F i).vertices ⊆ {x | ∃ j, x ∈ (R (i, j)).walk.support} := by
    intro x hx
    have hc (h : x = S.mark (i, 0)) : ∃ j, x ∈ (R (i, j)).walk.support :=
      ⟨0, h.symm ▸ (hsupp i 0 ▸ Walk.start_mem_support (p i 0))⟩
    rcases hx with h | ⟨j, hj⟩
    · exact hc h
    change x ∈ (arm i j).support at hj
    rw [← Walk.cons_tail_support] at hj
    exact (List.mem_cons.mp hj).elim hc (fun ht => ⟨j, arm_support i j ht⟩)
  refine ⟨F, fun i j hij => Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨a, ha⟩ := cover i hx
  obtain ⟨b, hb⟩ := cover j hy
  exact Set.disjoint_left.mp (hR (fun h => hij (congrArg Prod.fst h))) ha hb

private theorem Fan.exists_marked_paths {d : ℕ} (F : Fan G X Y (d + 1)) :
    ∃ (S : Stars G X 1 d) (R : Fin (d + 1) → PathFromTo G (range S.mark) Y),
      supportsDisjoint R ∧ (∀ j, (R j).first = S.mark (0, j)) ∧
        ∀ j, {v | v ∈ (R j).walk.support} ⊆ F.vertices := by
  let mark (j : Fin (d + 1)) : V := Fin.cases F.centre (fun i => (F.arm i.succ).snd) j
  have hmark (i : Fin d) : mark i.succ ∈ (F.arm i.succ).support.tail :=
    (F.arm i.succ).snd_mem_tail_support (F.nontrivial _)
  have hcentre (j : Fin (d + 1)) : F.centre ∉ (F.arm j).support.tail :=
    (List.nodup_cons.mp (Walk.cons_tail_support (F.arm j) ▸ (F.isPath j).support_nodup)).1
  have hmarkinj : Function.Injective mark := by
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases (fun _ => rfl) (fun b he => ?_) j
      have he' : F.centre = mark b.succ := he
      exact False.elim (hcentre b.succ ((congrArg (· ∈ (F.arm b.succ).support.tail) he').mpr (hmark b)))
    · intro j
      refine Fin.cases (fun he => ?_) (fun b he => ?_) j
      · have he' : mark a.succ = F.centre := he
        exact False.elim (hcentre a.succ ((congrArg (· ∈ (F.arm a.succ).support.tail) he').mp (hmark a)))
      · by_contra hn
        exact Set.disjoint_left.mp (F.disjoint hn) (hmark a) (he.symm ▸ hmark b)
  let S : Stars G X 1 d := {
    mark := ⟨fun i => mark i.2, fun i j h =>
      Prod.ext (Subsingleton.elim _ _) (hmarkinj h)⟩
    centre_mem := fun _ => F.centre_mem
    edge := fun _ j => (F.arm j.succ).adj_snd (F.nontrivial _) }
  let p (j : Fin (d + 1)) : G.Walk (mark j) (F.tip j) :=
    Fin.cases (F.arm 0) (fun i => (F.arm i.succ).tail) j
  let R (j : Fin (d + 1)) : PathFromTo G (range S.mark) Y :=
    ⟨mark j, F.tip j, p j, Fin.cases (F.isPath 0) (fun i => (F.isPath i.succ).tail) j,
      mem_range_self (f := S.mark) (0, j), F.tip_mem j⟩
  have hsupp (j : Fin d) : (R j.succ).walk.support = (F.arm j.succ).support.tail :=
    (F.arm j.succ).support_tail_of_not_nil (F.nontrivial _)
  refine ⟨S, R, ?_, fun _ => rfl, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j
      refine Fin.cases (fun h => (h rfl).elim) (fun b h => ?_) j
      refine Set.disjoint_left.mpr (fun {v} h₀ hb => ?_)
      rw [mem_ofPred_eq, hsupp] at hb
      change v ∈ (F.arm 0).support at h₀
      rw [← Walk.cons_tail_support, List.mem_cons] at h₀
      rcases h₀ with rfl | h₀
      · exact hcentre _ hb
      · exact Set.disjoint_left.mp (F.disjoint h) h₀ hb
    · intro j
      refine Fin.cases ?_ (fun b h => ?_) j
      · intro h
        refine Set.disjoint_left.mpr (fun {v} ha h₀ => ?_)
        rw [mem_ofPred_eq, hsupp] at ha
        change v ∈ (F.arm 0).support at h₀
        rw [← Walk.cons_tail_support, List.mem_cons] at h₀
        rcases h₀ with rfl | h₀
        · exact hcentre _ ha
        · exact Set.disjoint_left.mp (F.disjoint h) ha h₀
      · exact Set.disjoint_left.mpr (fun {v} ha hb => by
          rw [mem_ofPred_eq, hsupp] at ha hb
          exact Set.disjoint_left.mp (F.disjoint h) ha hb)
  · intro j
    refine Fin.cases (fun _ h => Or.inr ⟨0, h⟩) (fun i v h => ?_) j
    rw [mem_ofPred_eq, hsupp] at h
    exact Or.inr ⟨i.succ, List.tail_subset _ h⟩

private def Stars.prepend {n d : ℕ} (S : Stars G X n d) (T : Stars G X 1 d)
    (h : Disjoint (range S.mark) (range T.mark)) : Stars G X (n + 1) d where
  mark := {
    toFun := fun ij => Fin.cases (T.mark (0, ij.2)) (fun i => S.mark (i, ij.2)) ij.1
    inj' := by
      rintro ⟨i, j⟩ ⟨k, l⟩
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases (fun he => ?_) (fun b he => ?_) k
        · have eq : ((0 : Fin 1), j) = (0, l) := T.mark.injective he
          have hj : j = l := congrArg Prod.snd eq
          exact Prod.ext rfl hj
        · exact False.elim (Set.disjoint_left.mp h (mem_range_self (f := S.mark) (b, l))
            ⟨(0, j), he⟩)
      · refine Fin.cases (fun he => ?_) (fun b he => ?_) k
        · exact False.elim (Set.disjoint_left.mp h (mem_range_self (f := S.mark) (a, j))
            ⟨(0, l), he.symm⟩)
        · have eq : (a, j) = (b, l) := S.mark.injective he
          have hj : j = l := congrArg Prod.snd eq
          exact Prod.ext (congrArg Fin.succ (congrArg Prod.fst eq)) hj }
  centre_mem := fun i => Fin.cases (T.centre_mem 0) S.centre_mem i
  edge := fun i j => Fin.cases (T.edge 0 j) (fun a => S.edge a j) i

private theorem Stars.range_prepend {n d : ℕ} (S : Stars G X n d) (T : Stars G X 1 d)
    (h : Disjoint (range S.mark) (range T.mark)) :
    range (S.prepend T h).mark = range S.mark ∪ range T.mark := by
  ext v
  constructor
  · rintro ⟨⟨i, j⟩, he⟩
    revert he
    refine Fin.cases (fun he => Or.inr ⟨(0, j), he⟩) (fun a he => Or.inl ⟨(a, j), he⟩) i
  · rintro (⟨⟨i, j⟩, he⟩ | ⟨⟨i, j⟩, he⟩)
    · exact ⟨(i.succ, j), he⟩
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨(0, j), he⟩

/-- Liu–Thomas Theorem 3.5 in the fan form, with a bound sufficient for
every positive number of arms and in particular the four-arm application. -/
theorem lt2019_3_5 [Finite V] (hXY : Disjoint X Y) (m d : ℕ) :
    (∃ F : Fin m → Fan G X Y (d + 1), Pairwise fun i j ↦ Disjoint (F i).vertices (F j).vertices) ∨
      ∃ C : Set V, C.ncard ≤ (m * (d + 1)) ^ (d + 2) ∧
        ∀ F : Fan G X Y (d + 1), ∃ v, v ∈ F.vertices ∧ v ∈ C := by
  classical
  by_cases hm : Packed G X Y m d
  · obtain ⟨S, hS⟩ := hm
    exact Or.inl (S.toFans hS hXY)
  right
  let n := Nat.findGreatest (fun n => Packed G X Y n d) m
  have hzero : Packed G X Y 0 d := packed_zero d
  have hpacked : Packed G X Y n d := Nat.findGreatest_spec (P := fun n => Packed G X Y n d)
    (Nat.zero_le m) hzero
  have hn : n < m := Nat.lt_of_le_of_ne (Nat.findGreatest_le _) (fun he => hm (he ▸ hpacked))
  obtain ⟨S, hS⟩ := hpacked
  let A := range S.mark
  have hcA : A.ncard = n * (d + 1) := by
    rw [ncard_range_of_injective S.mark.injective, Nat.card_eq_fintype_card]
    simp
  have hrank (s : TerminalSeparation G A Y) : A.ncard ≤ s.rank := by
    rw [hcA]
    obtain ⟨R, hR⟩ := hS
    change n * (d + 1) ≤ s.boundary.ncard
    simpa using card_of_path_hits hR (fun i =>
      s.walk_hits (R i).walk (s.source (R i).first_mem) (s.sink (R i).last_mem))
  let k := A.ncard + d
  obtain ⟨C, hAC, hcard, hcover⟩ := TerminalSeparation.exists_cover k (by dsimp [k]; omega) hrank
  have hk : k + 1 ≤ m * (d + 1) := by
    have hh := Nat.mul_le_mul_right (d + 1) (show n + 1 ≤ m by omega)
    simp only [Nat.add_mul, one_mul] at hh
    dsimp [k]
    omega
  let b := m * (d + 1)
  have hb' : 1 ≤ b := (Nat.le_add_left 1 k).trans hk
  have hb : 1 ≤ b ^ (d + 1) := Nat.one_le_pow _ _ hb'
  have hp : (k + 1) ^ (d + 1) ≤ b ^ (d + 1) := Nat.pow_le_pow_left hk (d + 1)
  have hae : k - A.ncard + 1 = d + 1 := by dsimp [k]; omega
  rw [hae] at hcard
  refine ⟨C, hcard.trans ?_, ?_⟩
  · have hAb : A.ncard ≤ b - 1 := by dsimp [b, k] at *; omega
    have hq : b - 1 ≤ (b - 1) * b ^ (d + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (b - 1) hb
    change A.ncard + (k + 1) ^ (d + 1) ≤ b ^ (d + 2)
    have hbe : b - 1 + 1 = b := Nat.sub_add_cancel hb'
    calc
      _ ≤ (b - 1) * b ^ (d + 1) + b ^ (d + 1) := Nat.add_le_add (hAb.trans hq) hp
      _ = (b - 1 + 1) * b ^ (d + 1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = b ^ (d + 2) := by
        rw [hbe, Nat.mul_comm]
        exact (pow_succ b (d + 1)).symm
  · intro F
    by_contra! hF
    obtain ⟨T, R, hR, hfirst, hsupp⟩ := F.exists_marked_paths
    have hTC (v : V) (hv : v ∈ range T.mark) : v ∉ C := by
      obtain ⟨⟨i, j⟩, rfl⟩ := hv
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hF _ (hsupp j (hfirst j ▸ Walk.start_mem_support _))
    have hd : Disjoint (range S.mark) (range T.mark) :=
      Set.disjoint_left.mpr (fun {_} ha ht => hTC _ ht (hAC ha))
    let U := S.prepend T hd
    have hA : range U.mark = A ∪ range T.mark := S.range_prepend T hd
    rcases TerminalSeparation.paths_or_separation (G := G) (X := range U.mark) (Y := Y)
        ((n + 1) * (d + 1)) with paths | ⟨t, ht⟩
    · have hmax := Nat.le_findGreatest (P := fun n => Packed G X Y n d) (show n + 1 ≤ m by omega)
        ⟨U, paths⟩
      change n + 1 ≤ n at hmax
      omega
    have hsA : A ⊆ t.left := fun _ h => t.source (hA ▸ Or.inl h)
    let t' : TerminalSeparation G A Y := ⟨t.left, t.right, t.covers, t.noEdge, hsA, t.sink⟩
    have ht' : t'.rank ≤ k := by
      change t.rank ≤ k
      simp only [Nat.add_mul, one_mul] at ht
      dsimp [k]
      omega
    obtain ⟨u, hu, hub⟩ := hcover t' ht'
    have hres : (u.boundary \ C).ncard ≤ d := hub.trans (by dsimp [k] at ht'; omega)
    have hpaths : d + 1 ≤ (u.boundary \ C).ncard := by
      simpa using card_of_path_hits hR (fun j => by
        have hs : (R j).first ∈ u.left := hu.1 (t.source (hA ▸ Or.inr (R j).first_mem))
        obtain ⟨v, hv, hvb⟩ := u.walk_hits (R j).walk hs (u.sink (R j).last_mem)
        exact ⟨v, hv, hvb, hF _ (hsupp j hv)⟩)
    omega

end Paper2.ExtLinkages
