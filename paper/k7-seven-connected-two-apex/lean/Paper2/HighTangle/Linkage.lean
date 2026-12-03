module

public import Paper2.Elementary
public import GraphMinor.Menger.SimpleGraph
import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set GraphMinor

variable {V : Type} {G : SimpleGraph V}

/-- Every vertex of the source set starts a path in a vertex-disjoint linkage. -/
def Linkable [Finite V] (G : SimpleGraph V) (X Y : Set V) : Prop :=
  HasDisjointPaths G X Y X.ncard

private structure VertexSeparation (G : SimpleGraph V) where
  left : Set V
  right : Set V
  cover : left ∪ right = univ
  no_edge : ∀ ⦃x y⦄, x ∈ left \ right → y ∈ right \ left → ¬ G.Adj x y

private def VertexSeparation.flip (S : VertexSeparation G) : VertexSeparation G where
  left := S.right
  right := S.left
  cover := (union_comm _ _).trans S.cover
  no_edge := fun _ _ hx hy h => S.no_edge hy hx h.symm

private def VertexSeparation.join (S T : VertexSeparation G) : VertexSeparation G where
  left := S.left ∪ T.left
  right := S.right ∩ T.right
  cover := by rw [union_inter_distrib_left]; grind [S.cover, T.cover]
  no_edge := by
    intro x y hx hy hxy
    have hcS : x ∈ S.left ∨ x ∈ S.right := show x ∈ S.left ∪ S.right from S.cover ▸ trivial
    have hcT : x ∈ T.left ∨ x ∈ T.right := show x ∈ T.left ∪ T.right from T.cover ▸ trivial
    by_cases hS : x ∈ S.right
    · have hnT : x ∉ T.right := fun hT => hx.2 ⟨hS, hT⟩
      exact T.no_edge ⟨hcT.resolve_right hnT, hnT⟩ ⟨hy.1.2, fun h => hy.2 (Or.inr h)⟩ hxy
    · exact S.no_edge ⟨hcS.resolve_right hS, hS⟩ ⟨hy.1.1, fun h => hy.2 (Or.inl h)⟩ hxy

private def VertexSeparation.meet (S T : VertexSeparation G) : VertexSeparation G :=
  (S.flip.join T.flip).flip

private noncomputable def VertexSeparation.size (S : VertexSeparation G) : ℕ :=
  (S.left ∩ S.right).ncard

private theorem VertexSeparation.corner_bound [Finite V] (S T : VertexSeparation G) :
    (S.join T).size + (S.meet T).size ≤ S.size + T.size := by
  let P := (S.left ∪ T.left) ∩ (S.right ∩ T.right)
  let Q := (S.left ∩ T.left) ∩ (S.right ∪ T.right)
  let A := S.left ∩ S.right
  let B := T.left ∩ T.right
  have hu : P ∪ Q ⊆ A ∪ B := by
    rintro x (⟨hx | hx, hr, ht⟩ | ⟨⟨hs, ht⟩, hr | hr⟩)
    · exact Or.inl ⟨hx, hr⟩
    · exact Or.inr ⟨hx, ht⟩
    · exact Or.inl ⟨hs, hr⟩
    · exact Or.inr ⟨ht, hr⟩
  have hi : P ∩ Q ⊆ A ∩ B := by
    rintro x ⟨⟨_, hs, ht⟩, ⟨⟨hS, hT⟩, _⟩⟩
    exact ⟨⟨hS, hs⟩, ⟨hT, ht⟩⟩
  have hu' := ncard_le_ncard hu
  have hi' := ncard_le_ncard hi
  have hPQ := ncard_union_add_ncard_inter P Q
  have hAB := ncard_union_add_ncard_inter A B
  change P.ncard + Q.ncard ≤ A.ncard + B.ncard
  omega

private theorem VertexSeparation.hits_walk (S : VertexSeparation G) {u v : V}
    (p : G.Walk u v) (hu : u ∈ S.left) (hv : v ∈ S.right) :
    ∃ x ∈ p.support, x ∈ S.left ∩ S.right := by
  induction p with
  | nil => exact ⟨_, by simp, hu, hv⟩
  | @cons u v w e p ih =>
    by_cases hr : u ∈ S.right
    · exact ⟨u, by simp, hu, hr⟩
    have hl : v ∈ S.left := by
      by_contra hn
      have h : v ∈ S.left ∪ S.right := S.cover ▸ mem_univ v
      exact S.no_edge ⟨hu, hr⟩ ⟨h.resolve_left hn, hn⟩ e
    obtain ⟨x, hx, hport⟩ := ih hl hv
    exact ⟨x, List.mem_cons_of_mem _ hx, hport⟩

private theorem card_le_of_hits [Finite V] {X Y Z : Set V} {k : ℕ}
    (hP : HasDisjointPaths G X Y k)
    (hZ : ∀ p : PathFromTo G X Y, ∃ x ∈ p.walk.support, x ∈ Z) : k ≤ Z.ncard := by
  obtain ⟨P, hP⟩ := hP
  choose hit hs hz using fun i => hZ (P i)
  let f : Fin k → Z := fun i => ⟨hit i, hz i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have he : hit i = hit j := congrArg Subtype.val hij
    exact Set.disjoint_left.1 (hP hne) (hs i) (he ▸ hs j)
  simpa using Nat.card_le_card_of_injective f hinj

private theorem VertexSeparation.linkable_bound [Finite V] (S : VertexSeparation G)
    {X Y : Set V} (hX : X ⊆ S.left) (hY : Y ⊆ S.right) (h : Linkable G X Y) :
    X.ncard ≤ S.size :=
  card_le_of_hits h (fun p => S.hits_walk p.walk (hX p.first_mem) (hY p.last_mem))

private theorem separation_of_not_linkable [Finite V] {X Y : Set V}
    (h : ¬ Linkable G X Y) :
    ∃ S : VertexSeparation G, X ⊆ S.left ∧ Y ⊆ S.right ∧ S.size < X.ncard := by
  classical
  have hZ : ∃ Z : Set V, (∀ P : PathFromTo G X Y, ∃ x ∈ P.walk.support, x ∈ Z) ∧
      Z.ncard < X.ncard := by
    by_contra! hn
    exact h (Menger.exists_disjointPaths G X Y inferInstance _ hn)
  obtain ⟨Z, hhit, hcard⟩ := hZ
  let R : Set V := {v | ∃ a ∈ X, ∃ p : G.Walk a v, ∀ x ∈ p.support, x ∉ Z}
  have hRZ : Disjoint R Z := disjoint_left.2 (fun _ ⟨_, _, p, hp⟩ => hp _ p.end_mem_support)
  have hRY : Disjoint R Y := by
    refine disjoint_left.2 ?_
    rintro v ⟨a, ha, p, hp⟩ hv
    obtain ⟨x, hx, hZ⟩ := hhit ⟨a, v, p.toPath.val, p.toPath.property, ha, hv⟩
    exact hp x (p.support_toPath_subset_support hx) hZ
  let S : VertexSeparation G :=
    { left := R ∪ Z
      right := Rᶜ
      cover := by
        ext x
        simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
        tauto
      no_edge := by
        intro u v hu hv huv
        have huR : u ∈ R := Classical.not_not.mp hu.2
        obtain ⟨a, ha, p, hp⟩ := huR
        apply hv.2
        refine Or.inl ⟨a, ha, p.append huv.toWalk, ?_⟩
        intro x hx
        rw [Walk.support_append] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hp x hx
        · simpa [Adj.toWalk] using show x ∉ Z from by
            have h : x = v := by simpa [Adj.toWalk] using hx
            exact h ▸ fun hz => hv.2 (Or.inr hz) }
  refine ⟨S, ?_, fun x hy hr => disjoint_left.1 hRY hr hy, ?_⟩
  · intro v hv
    by_cases hz : v ∈ Z
    · exact Or.inr hz
    · exact Or.inl ⟨v, hv, .nil, by simpa⟩
  · exact lt_of_le_of_lt (ncard_le_ncard (show S.left ∩ S.right ⊆ Z from
      fun _ ⟨hl, hr⟩ => hl.resolve_left hr)) hcard

/-- Augment a linkage while keeping every prescribed starting vertex. -/
theorem linkable_insert [Finite V] {I U Y : Set V}
    (hI : Linkable G I Y) (hU : Linkable G U Y) (hcard : I.ncard < U.ncard) :
    ∃ x ∈ U \ I, Linkable G (insert x I) Y := by
  classical
  by_contra! hnone
  let := Fintype.ofFinite V
  let candidates : Finset (Set V) := (Finset.univ (α := Set V)).filter
    (fun L => ∃ S : VertexSeparation G, L = S.left ∧ I ⊆ L ∧ Y ⊆ S.right ∧ S.size = I.ncard)
  have hstart : I ∈ candidates := by
    let S : VertexSeparation G :=
      ⟨I, univ, union_univ _, fun _ _ h _ _ => h.2 trivial⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, S, rfl, Subset.rfl, subset_univ _, by
      simp [S, VertexSeparation.size]⟩
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image candidates ncard ⟨I, hstart⟩
  obtain ⟨S, rfl, hIS, hYS, hS⟩ := (Finset.mem_filter.1 hL).2
  have hUS : U ⊆ S.left := by
    intro x hx
    by_contra hxS
    have hxI : x ∉ I := fun h => hxS (hIS h)
    obtain ⟨T, hXT, hYT, hT⟩ := separation_of_not_linkable (hnone x ⟨hx, hxI⟩)
    have hIT : I ⊆ T.left := (subset_insert x I).trans hXT
    have hmeet := (S.meet T).linkable_bound (subset_inter hIS hIT)
      (hYS.trans subset_union_left) hI
    have hjoin := (S.join T).linkable_bound (hIS.trans subset_union_left)
      (subset_inter hYS hYT) hI
    have hsubmod := S.corner_bound T
    rw [ncard_insert_of_notMem hxI] at hT
    have horder : (S.join T).size = I.ncard := by omega
    have hmem : (S.join T).left ∈ candidates := by
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, S.join T, rfl,
        hIS.trans subset_union_left, subset_inter hYS hYT, horder⟩
    have hstrict : S.left ⊂ (S.join T).left := by
      refine ssubset_iff_subset_ne.2 ⟨subset_union_left, ?_⟩
      intro he
      exact hxS (he.symm ▸ (show x ∈ S.left ∪ T.left from Or.inr (hXT (mem_insert x I))))
    exact (not_lt_of_ge (hmax _ hmem)) (ncard_lt_ncard hstrict)
  exact (not_le_of_gt hcard) (hS ▸ S.linkable_bound hUS hYS hU)

/-- Extend the prescribed sources inside their union with a second linkable set. -/
theorem linkable_extend [Finite V] {I U Y : Set V}
    (hI : Linkable G I Y) (hU : Linkable G U Y) :
    ∃ J : Set V, I ⊆ J ∧ J ⊆ I ∪ U ∧ Linkable G J Y ∧ U.ncard ≤ J.ncard := by
  classical
  let := Fintype.ofFinite V
  let candidates : Finset (Set V) := Finset.univ.filter
    (fun J => I ⊆ J ∧ J ⊆ I ∪ U ∧ Linkable G J Y)
  have hstart : I ∈ candidates :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Subset.rfl, subset_union_left, hI⟩
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image candidates ncard ⟨I, hstart⟩
  obtain ⟨hIJ, hsub, hlink⟩ := (Finset.mem_filter.1 hJ).2
  refine ⟨J, hIJ, hsub, hlink, ?_⟩
  by_contra! hlt
  obtain ⟨x, hx, hl⟩ := linkable_insert hlink hU hlt
  have hmem : insert x J ∈ candidates := Finset.mem_filter.2
    ⟨Finset.mem_univ _, hIJ.trans (subset_insert x J), insert_subset (Or.inr hx.1) hsub, hl⟩
  have hle := hmax _ hmem
  rw [ncard_insert_of_notMem hx.2] at hle
  omega

/-- A linkage indexed directly by its starting vertices. -/
structure SourceLinkage (G : SimpleGraph V) (X Y : Set V) where
  finish : X → V
  finish_mem : ∀ x, finish x ∈ Y
  walk : ∀ x : X, G.Walk x.val (finish x)
  isPath : ∀ x, (walk x).IsPath
  disjoint : Pairwise fun x y => Disjoint {v | v ∈ (walk x).support} {v | v ∈ (walk y).support}

theorem linkable_iff_sourceLinkage [Finite V] {X Y : Set V} :
    Linkable G X Y ↔ Nonempty (SourceLinkage G X Y) := by
  classical
  constructor
  · rintro ⟨P, hd⟩
    let start (i : Fin X.ncard) : X := ⟨(P i).first, (P i).first_mem⟩
    have hinj : Function.Injective start := by
      intro i j he
      by_contra hne
      have h : (P i).first = (P j).first := congrArg Subtype.val he
      have hm : (P i).first ∈ (P j).walk.support := by rw [h]; exact (P j).walk.start_mem_support
      exact Set.disjoint_left.1 (hd hne) (P i).walk.start_mem_support hm
    have hbij : Function.Bijective start :=
      (Nat.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
    let e := (Equiv.ofBijective start hbij).symm
    have he (x : X) : (P (e x)).first = x.val := congrArg Subtype.val (e.symm_apply_apply x)
    refine ⟨{
      finish := fun x => (P (e x)).last
      finish_mem := fun x => (P (e x)).last_mem
      walk := fun x => (P (e x)).walk.copy (he x) rfl
      isPath := fun x => by simpa using (P (e x)).isPath
      disjoint := fun x y h => by simpa using hd (e.injective.ne h) }⟩
  · rintro ⟨L⟩
    let := Fintype.ofFinite X
    let e : Fin X.ncard ≃ X := (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).symm
    exact ⟨fun k => ⟨(e k).val, L.finish (e k), L.walk (e k), L.isPath (e k),
      (e k).2, L.finish_mem (e k)⟩, fun _ _ h => L.disjoint (e.injective.ne h)⟩

theorem Linkable.mono [Finite V] {X X' Y : Set V}
    (h : Linkable G X' Y) (hX : X ⊆ X') : Linkable G X Y := by
  obtain ⟨L⟩ := linkable_iff_sourceLinkage.1 h
  let f : X ↪ X' := ⟨fun x => ⟨x, hX x.2⟩, fun _ _ h => Subtype.ext (congrArg (fun x : X' => x.val) h)⟩
  exact linkable_iff_sourceLinkage.2 ⟨{
    finish := fun x => L.finish (f x)
    finish_mem := fun x => L.finish_mem (f x)
    walk := fun x => L.walk (f x)
    isPath := fun x => L.isPath (f x)
    disjoint := fun _ _ h => L.disjoint (f.injective.ne h) }⟩

/-- One of the disjoint blocks can be added in full, preserving the linkage
from the previous rounds. -/
theorem linkable_add_block [Finite V] {m : ℕ} {I Y : Set V}
    (B : Fin m → Set V) (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hout : ∀ i, Disjoint I (B i)) (hI : Linkable G I Y)
    (hU : Linkable G (⋃ i, B i) Y) (hsmall : I.ncard < m) :
    ∃ i, ∃ J : Set V, J = I ∪ B i ∧ Linkable G J Y := by
  classical
  let U := ⋃ i, B i
  obtain ⟨J, hIJ, hJsub, hJlink, hcard⟩ := linkable_extend hI hU
  have block_sub : ∃ i, B i ⊆ J := by
    by_contra! hn
    have missing (i : Fin m) : ∃ x, x ∈ B i ∧ x ∉ J := by
      have h := hn i
      simp only [subset_def, not_forall] at h
      obtain ⟨x, hx, hJ⟩ := h
      exact ⟨x, hx, hJ⟩
    choose x hxB hxJ using missing
    let missed : Fin m → ↥(U \ J) := fun i => ⟨x i, mem_iUnion.2 ⟨i, hxB i⟩, hxJ i⟩
    have hmiss : Function.Injective missed := by
      intro i j he
      by_contra hne
      have heq : x i = x j := congrArg Subtype.val he
      exact Set.disjoint_left.1 (hdisj hne) (hxB i) (heq ▸ hxB j)
    have hmissing : m ≤ (U \ J).ncard := by
      simpa using Nat.card_le_card_of_injective missed hmiss
    have hunion : U ∪ J = I ∪ U := by
      refine le_antisymm (union_subset subset_union_right hJsub) ?_
      exact union_subset (hIJ.trans subset_union_right) subset_union_left
    have hUdisj : Disjoint I U := by
      rw [disjoint_iUnion_right]
      exact hout
    have hs : (U ∪ J) \ J = U \ J := by
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
    change U.ncard ≤ J.ncard at hcard
    have hsplit := ncard_sdiff_add_ncard_of_subset
      (subset_union_right : J ⊆ U ∪ J)
    rw [hs, hunion, ncard_union_eq hUdisj] at hsplit
    omega
  obtain ⟨i, hi⟩ := block_sub
  exact ⟨i, _, rfl, hJlink.mono (union_subset hIJ hi)⟩

end Paper2.HighTangle
