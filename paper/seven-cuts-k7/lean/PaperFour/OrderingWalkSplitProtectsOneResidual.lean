import PaperFour.WalkNodup

namespace PaperFour.OrderingWalkSplitProtectsOneResidual
open C21 C21.Graph Finset
open scoped Classical
private theorem ordering_support_ends {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    u ∈ p.support.toFinset ∧ v ∈ p.support.toFinset := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | @cons u w v e p ih =>
    change u ∈ (u :: p.support).toFinset ∧ v ∈ (u :: p.support).toFinset
    rw [List.toFinset_cons]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ih.2⟩
private theorem ordering_insert_connected {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} {S : Finset V} (e : H.Adj u v) (hv : v ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, Within H (fun w => w ∈ S) a b) :
    ∀ a ∈ insert u S, ∀ b ∈ insert u S, Within H (fun w => w ∈ insert u S) a b := by
  have huu : Within H (fun w => w ∈ insert u S) u u := .refl (by simp)
  have root : ∀ a ∈ insert u S, Within H (fun w => w ∈ insert u S) u a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with hau | haS
    · rw [hau]
      exact huu
    · have hva : Within H (fun w => w ∈ insert u S) v a :=
        (hS v hv a haS).mono (fun _ hw => Finset.mem_insert_of_mem hw)
      exact (huu.step e (Finset.mem_insert_of_mem hv)).trans hva
  exact fun a ha b hb => (root a ha).reverse.trans (root b hb)

private theorem ordering_support_connected {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (p : H.Walk u v) :
    ∀ a ∈ p.support.toFinset, ∀ b ∈ p.support.toFinset,
      Within H (fun w => w ∈ p.support.toFinset) a b := by
  induction p with
  | nil =>
    intro a ha b hb
    simp [SimpleGraph.Walk.support] at ha hb
    rw [ha, hb]
    exact .refl (by simp [SimpleGraph.Walk.support])
  | @cons u w v e p ih =>
    change ∀ a ∈ (u :: p.support).toFinset, ∀ b ∈ (u :: p.support).toFinset,
      Within H (fun x => x ∈ (u :: p.support).toFinset) a b
    rw [List.toFinset_cons]
    exact ordering_insert_connected e (ordering_support_ends p).1 ih
private theorem ordering_split_distinct_support {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (p : H.Walk u v) (hp : p.IsPath)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ p.support.toFinset) (hy : y ∈ p.support.toFinset) :
    ∃ J K : Finset V, J ∪ K = p.support.toFinset ∧ Disjoint J K ∧ u ∈ J ∧ v ∈ K ∧
      (∀ a ∈ J, ∀ b ∈ J, Within H (fun w => w ∈ J) a b) ∧
      (∀ a ∈ K, ∀ b ∈ K, Within H (fun w => w ∈ K) a b) ∧
      (∃ a ∈ J, ∃ b ∈ K, H.Adj a b) ∧
      ((x ∈ J ∧ y ∈ K) ∨ (y ∈ J ∧ x ∈ K)) := by
  revert hp hx hy
  induction p with
  | nil =>
    intro _ hx hy
    simp [SimpleGraph.Walk.support] at hx hy
    exact (hxy (hx.trans hy.symm)).elim
  | @cons u w v e p ih =>
    intro hp hx hy
    have hn : (SimpleGraph.Walk.cons e p).support.Nodup := by
      first
      | exact hp
      | exact hp.support_nodup
      | exact hp.nodup_support
      | simpa only [SimpleGraph.Walk.isPath_def] using hp
    change (u :: p.support).Nodup at hn
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    have hnS : u ∉ p.support.toFinset := by simpa using hnot
    have heq : (SimpleGraph.Walk.cons e p).support.toFinset = insert u p.support.toFinset := by
      change (u :: p.support).toFinset = insert u p.support.toFinset
      rw [List.toFinset_cons]
    rw [heq] at hx hy ⊢
    by_cases hu : x = u ∨ y = u
    · refine ⟨{u}, p.support.toFinset, ?_, ?_, by simp, (ordering_support_ends p).2,
        ?_, ordering_support_connected p, ⟨u, by simp, w, (ordering_support_ends p).1, e⟩, ?_⟩
      · ext a
        simp
      · apply Finset.disjoint_left.mpr
        intro a ha hb
        rw [Finset.mem_singleton.mp ha] at hb
        exact hnS hb
      · intro a ha b hb
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact .refl (by simp)
      · rcases hu with hxu | hyu
        · exact Or.inl ⟨Finset.mem_singleton.mpr hxu,
            (Finset.mem_insert.mp hy).resolve_left (fun h => hxy (hxu.trans h.symm))⟩
        · exact Or.inr ⟨Finset.mem_singleton.mpr hyu,
            (Finset.mem_insert.mp hx).resolve_left (fun h => hxy (h.trans hyu.symm))⟩
    · have hp' : p.IsPath := by
        first
        | exact hnodup
        | exact ⟨hnodup⟩
        | simpa only [SimpleGraph.Walk.isPath_def] using hnodup
      have hx' : x ∈ p.support.toFinset :=
        (Finset.mem_insert.mp hx).resolve_left (fun h => hu (Or.inl h))
      have hy' : y ∈ p.support.toFinset :=
        (Finset.mem_insert.mp hy).resolve_left (fun h => hu (Or.inr h))
      obtain ⟨J, K, hU, hD, hwJ, hvK, hJ, hK, hT, hsep⟩ := ih hp' hx' hy'
      refine ⟨insert u J, K, ?_, ?_, by simp, hvK,
        ordering_insert_connected e hwJ hJ, hK, ?_, ?_⟩
      · rw [← hU]
        ext a
        simp [or_assoc]
      · apply Finset.disjoint_left.mpr
        intro a ha hk
        rcases Finset.mem_insert.mp ha with hau | hj
        · have hat : a ∈ p.support.toFinset := by
            rw [← hU]
            exact Finset.mem_union.mpr (Or.inr hk)
          rw [hau] at hat
          exact hnS hat
        · exact Finset.disjoint_left.mp hD hj hk
      · obtain ⟨a, ha, b, hb, hab⟩ := hT
        exact ⟨a, Finset.mem_insert_of_mem ha, b, hb, hab⟩
      · rcases hsep with ⟨hxJ, hyK⟩ | ⟨hyJ, hxK⟩
        · exact Or.inl ⟨Finset.mem_insert_of_mem hxJ, hyK⟩
        · exact Or.inr ⟨Finset.mem_insert_of_mem hyJ, hxK⟩
theorem ordering_walk_split_protects_one_residual : ∀ (G : Graph) (E : Finset (Fin G.n)) (z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let L := l.support.toFinset; let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun S S' : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; z ≠ t → l.IsPath → f z = 2 → f t = 3 → (∀ w ∈ L, f w = 2 ∨ f w = 3) → ∃ J K : Finset (Fin G.n), J ∪ K = L ∧ Disjoint J K ∧ z ∈ J ∧ t ∈ K ∧ conn J ∧ conn K ∧ touch J K ∧ (¬ touch E J → ∀ a ∈ E, ∀ b ∈ L, f b = 2 → ¬ G.graph.Adj a b) ∧ (¬ touch E K → ∀ a ∈ E, ∀ b ∈ L, f b = 3 → ¬ G.graph.Adj a b) := by
  intro G E z t l f
  dsimp only
  intro hzt hp hz ht _hcol
  let L := l.support.toFinset
  let R : Fin G.n → Prop := fun b => ∃ a ∈ E, G.graph.Adj a b
  let P : Prop := ∃ b ∈ L, f b = 2 ∧ R b
  let Q : Prop := ∃ b ∈ L, f b = 3 ∧ R b
  have hdiff {x y : Fin G.n} (hx : f x = 2) (hy : f y = 3) : x ≠ y := by
    intro h
    have hne : (2 : Fin 6) ≠ 3 := by decide
    exact hne (hx.symm.trans ((congrArg f h).trans hy))
  obtain ⟨hzL, htL⟩ := ordering_support_ends l
  have hpick : ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧
      (P → R x ∧ (R y ∨ y = t)) ∧ (Q → R y ∧ (R x ∨ x = z)) := by
    by_cases hP : P
    · obtain ⟨x, hxL, hx, hrx⟩ := hP
      by_cases hQ : Q
      · obtain ⟨y, hyL, hy, hry⟩ := hQ
        exact ⟨x, hxL, y, hyL, hdiff hx hy,
          fun _ => ⟨hrx, Or.inl hry⟩, fun _ => ⟨hry, Or.inl hrx⟩⟩
      · exact ⟨x, hxL, t, htL, hdiff hx ht,
          fun _ => ⟨hrx, Or.inr rfl⟩, fun h => (hQ h).elim⟩
    · by_cases hQ : Q
      · obtain ⟨y, hyL, hy, hry⟩ := hQ
        exact ⟨z, hzL, y, hyL, hdiff hz hy,
          fun h => (hP h).elim, fun _ => ⟨hry, Or.inr rfl⟩⟩
      · exact ⟨z, hzL, t, htL, hzt, fun h => (hP h).elim, fun h => (hQ h).elim⟩
  obtain ⟨x, hxL, y, hyL, hxy, hP, hQ⟩ := hpick
  obtain ⟨J, K, hU, hD, hzJ, htK, hJ, hK, hT, hsep⟩ :=
    ordering_split_distinct_support l hp hxy hxL hyL
  refine ⟨J, K, hU, hD, hzJ, htK, hJ, hK, hT, ?_, ?_⟩
  · intro hn a ha b hb hfb hab
    obtain ⟨hrx, hyt⟩ := hP ⟨b, hb, hfb, a, ha, hab⟩
    have hcontact : ∃ c ∈ J, R c := by
      rcases hsep with ⟨hxJ, hyK⟩ | ⟨hyJ, hxK⟩
      · exact ⟨x, hxJ, hrx⟩
      · rcases hyt with hry | hyt
        · exact ⟨y, hyJ, hry⟩
        · rw [hyt] at hyJ
          exact (Finset.disjoint_left.mp hD hyJ htK).elim
    obtain ⟨c, hc, d, hd, hdc⟩ := hcontact
    exact hn ⟨d, hd, c, hc, hdc⟩
  · intro hn a ha b hb hfb hab
    obtain ⟨hry, hxz⟩ := hQ ⟨b, hb, hfb, a, ha, hab⟩
    have hcontact : ∃ c ∈ K, R c := by
      rcases hsep with ⟨hxJ, hyK⟩ | ⟨hyJ, hxK⟩
      · exact ⟨y, hyK, hry⟩
      · rcases hxz with hrx | hxz
        · exact ⟨x, hxK, hrx⟩
        · rw [hxz] at hxK
          exact (Finset.disjoint_left.mp hD hzJ hxK).elim
    obtain ⟨c, hc, d, hd, hdc⟩ := hcontact
    exact hn ⟨d, hd, c, hc, hdc⟩

end PaperFour.OrderingWalkSplitProtectsOneResidual

#print axioms PaperFour.OrderingWalkSplitProtectsOneResidual.ordering_walk_split_protects_one_residual
