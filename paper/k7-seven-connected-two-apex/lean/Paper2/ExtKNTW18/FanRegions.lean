module

public import Paper2.ExtKNTW18.Fans
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section10e
import GraphMinor.GM11.Walks
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

private theorem arm_into_region {A : Graph V E} {z : V}
    (hA : A ≤ S.G) (hz : z ∉ V(A))
    (hreach : ∀ a ∈ V(A), ∃ b ∈ S.Ω.bar, Nonempty (GraphWalk A a b))
    (hadj : ∃ a ∈ V(A), S.G.Adj a z) :
    ∃ (b : V) (P : Graph V E), b ∈ S.Ω.bar ∩ V(A) ∧
      IsGraphPathWithEnds S.G P z b ∧ V(P) \ {z} ⊆ V(A) ∧
      V(P) ∩ S.Ω.bar ⊆ {z, b} := by
  obtain ⟨a, ha, e, he⟩ := hadj
  obtain ⟨b, hb, ⟨W⟩⟩ := hreach a ha
  obtain ⟨W', hW'⟩ := exists_walk_up_of_le hA W
  let T := GraphWalk.cons he.symm W'
  obtain ⟨z', hz', b', hb', P, _, hs, hP⟩ :=
    exists_isFromToPathWithEnds_of_walk T (X := {z}) (Y := S.Ω.bar \ {z})
      (mem_singleton z) ⟨hb, fun eq => hz (eq ▸ W.mem_vertexSet_of_mem_support W.end_mem_support)⟩
  have heq : z' = z := hz'
  subst z'
  have hpart : V(P) \ {z} ⊆ V(A) := by
    intro w hw
    have hh : w ∈ z :: W'.support := hs hw.1
    have hw' := (List.mem_cons.mp hh).resolve_left hw.2
    rw [hW'.1] at hw'
    exact (walkSubgraph_le W).vertexSet_mono (vertexSet_walkSubgraph W ▸ hw')
  refine ⟨b', P, ⟨hb'.1, hpart ⟨hP.1.right_mem, hb'.2⟩⟩, hP.1, hpart, ?_⟩
  rintro w ⟨hw, hwbar⟩
  by_cases heq : w = z
  · exact Or.inl heq
  · exact Or.inr (hP.2.2 ▸ And.intro hw (show w ∈ S.Ω.bar \ {z} from ⟨hwbar, heq⟩))

/-- Ordered disjoint regions with two attachments give a fan when every
attachment can reach a boundary vertex inside its region. The arms retain
their regions, even if the two attachments meet different components. -/
theorem fan_in_many_disjoint_rooted_regions {m r : ℕ} (hm : 1 ≤ m) (A : Fin r → Graph V E)
    {Z : Set V} (hZ : Z.Finite) (hmany : (m - 1) * (Z.ncard * Z.ncard) < r)
    (hA : ∀ i, A i ≤ S.G)
    (hreach : ∀ i a, a ∈ V(A i) → ∃ b ∈ S.Ω.bar, Nonempty (GraphWalk (A i) a b))
    (havoid : ∀ i, Disjoint V(A i) Z)
    (hdis : Pairwise fun i j => Disjoint V(A i) V(A j))
    (hbar : ∀ i, (S.Ω.bar ∩ V(A i)).Nonempty)
    (horder : ∀ f : Fin r → V, (∀ i, f i ∈ S.Ω.bar ∩ V(A i)) →
      S.Ω.IsClockwiseSeq (List.ofFn f))
    (hattach : ∀ i, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧
      (∃ a ∈ V(A i), S.G.Adj a x) ∧ ∃ b ∈ V(A i), S.G.Adj b y) :
    ∃ (e : Fin m ↪o Fin r) (x y : V) (u v : Fin m → V) (P Q : Fin m → Graph V E),
      x ∈ Z ∧ y ∈ Z ∧ IsFan S x y u v P Q ∧
      ∀ i, (V(P i) ∪ V(Q i)) \ {x, y} ⊆ V(A (e i)) := by
  classical
  choose x hx y hy hxy hX hY using hattach
  let f (i : Fin r) := (x i, y i)
  let K := hZ.toFinset ×ˢ hZ.toFinset
  have hmK (i : Fin r) (_ : i ∈ Finset.univ) : f i ∈ K :=
    Finset.mem_product.mpr ⟨hZ.mem_toFinset.mpr (hx i), hZ.mem_toFinset.mpr (hy i)⟩
  have hcount : K.card * (m - 1) < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_product, ← ncard_coe_finset,
      Finite.coe_toFinset, mul_comm]
    exact hmany
  obtain ⟨p, hp, hf⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmK hcount
  let J := Finset.univ.filter fun i => f i = p
  have hJ : m ≤ J.card := by
    change m - 1 < J.card at hf
    omega
  let e := J.orderEmbOfCardLe hJ
  have hpair (i : Fin m) : f (e i) = p :=
    (Finset.mem_filter.mp (J.orderEmbOfCardLe_mem hJ i)).2
  have hpZ := Finset.mem_product.mp hp
  have hp₁ := hZ.mem_toFinset.mp hpZ.1
  have hp₂ := hZ.mem_toFinset.mp hpZ.2
  have arms (i : Fin m) {z : V} (hz : z ∈ Z) (hadj : ∃ a ∈ V(A (e i)), S.G.Adj a z) :=
    arm_into_region (hA (e i)) (fun he => Set.disjoint_left.mp (havoid (e i)) he hz)
      (hreach (e i)) hadj
  choose u P hu hP hPu hPb using fun i =>
    arms i hp₁ (congrArg Prod.fst (hpair i) ▸ hX (e i))
  choose v Q hv hQ hQv hQb using fun i =>
    arms i hp₂ (congrArg Prod.snd (hpair i) ▸ hY (e i))
  have hne : p.1 ≠ p.2 := hpair ⟨0, by omega⟩ ▸ hxy (e ⟨0, by omega⟩)
  have hlocal (i : Fin m) : V(A (e i)) ⊆ V(S.G) \ ({p.1, p.2} : Set V) := by
    intro w hw
    refine ⟨(hA (e i)).vertexSet_mono hw, ?_⟩
    rintro (rfl | rfl)
    · exact Set.disjoint_left.mp (havoid (e i)) hw hp₁
    · exact Set.disjoint_left.mp (havoid (e i)) hw hp₂
  have loc (i : Fin m) : (V(P i) ∪ V(Q i)) \ {p.1, p.2} ⊆ V(A (e i)) := by
    rintro w ⟨hw | hw, hn⟩
    · exact hPu i ⟨hw, fun he => hn (Or.inl he)⟩
    · exact hQv i ⟨hw, fun he => hn (Or.inr he)⟩
  refine ⟨e, p.1, p.2, u, v, P, Q, hp₁, hp₂,
    ⟨hne, ?_, ?_, fun i j hij => (hdis (e.injective.ne hij)).mono (loc i) (loc j)⟩, loc⟩
  · intro a ha
    have hfeet (i : Fin m) : a i ∈ S.Ω.bar ∩ V(A (e i)) :=
      (ha i).elim (fun he => he.symm ▸ hu i) (fun he => he.symm ▸ hv i)
    choose b hb using hbar
    let g := Function.extend e a b
    have hg (i : Fin m) : g (e i) = a i := e.injective.extend_apply a b i
    have hg' (j : Fin r) : g j ∈ S.Ω.bar ∩ V(A j) := by
      by_cases hit : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hit
        rw [hg]
        exact hfeet i
      · rw [show g j = b j from Function.extend_apply' a b j hit]
        exact hb j
    apply (horder g hg').sublist
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let e' := ((Fin.castOrderIso (List.length_ofFn (f := a))).toOrderEmbedding.trans e).trans
      (Fin.castOrderIso (List.length_ofFn (f := g)).symm).toOrderEmbedding
    exact ⟨e', fun i => by
      simp only [List.get_ofFn]
      exact (hg _).symm⟩
  · exact fun i => ⟨hP i, hQ i, (hPu i).trans (hlocal i), (hQv i).trans (hlocal i),
      hPb i, hQb i, (hlocal i (hu i).2).2, (hlocal i (hv i).2).2⟩

/-- The connected-region instance of KNTW Lemma 8.1. -/
theorem fan_of_many_disjoint_regions {m r : ℕ} (hm : 1 ≤ m) (A : Fin r → Graph V E)
    {Z : Set V} (hZ : Z.Finite) (hmany : (m - 1) * (Z.ncard * Z.ncard) < r)
    (hA : ∀ i, A i ≤ S.G) (hconn : ∀ i, IsGraphConnected (A i))
    (havoid : ∀ i, Disjoint V(A i) Z)
    (hdis : Pairwise fun i j => Disjoint V(A i) V(A j))
    (hbar : ∀ i, (S.Ω.bar ∩ V(A i)).Nonempty)
    (horder : ∀ f : Fin r → V, (∀ i, f i ∈ S.Ω.bar ∩ V(A i)) →
      S.Ω.IsClockwiseSeq (List.ofFn f))
    (hattach : ∀ i, ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧
      (∃ a ∈ V(A i), S.G.Adj a x) ∧ ∃ b ∈ V(A i), S.G.Adj b y) :
    HasFan S m := by
  have hreach (i : Fin r) (a : V) (ha : a ∈ V(A i)) :
      ∃ b ∈ S.Ω.bar, Nonempty (GraphWalk (A i) a b) := by
    obtain ⟨b, hb, hv⟩ := hbar i
    exact ⟨b, hb, (hconn i).2 a ha b hv⟩
  obtain ⟨_, x, y, u, v, P, Q, _, _, hf, _⟩ :=
    fan_in_many_disjoint_rooted_regions hm A hZ hmany hA hreach havoid hdis hbar horder hattach
  exact ⟨x, y, u, v, P, Q, hf⟩

end Paper2.ExtKNTW18
