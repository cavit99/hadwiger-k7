import PaperFour.OrderingWalkSplitProtectsOneResidual
import PaperFour.WalkNodup

namespace PaperFour.OrderingDistinctEndRisksOrSafeSplit
open C21 C21.Graph Finset
open scoped Classical
private theorem support_start_mem {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {s t : V} (p : H.Walk s t) : s ∈ p.support.toFinset := by
  cases p <;> simp [SimpleGraph.Walk.support]

private theorem support_end_mem {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {s t : V} (p : H.Walk s t) : t ∈ p.support.toFinset := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | @cons a b c e q ih =>
      change c ∈ (a :: q.support).toFinset
      simp only [List.mem_toFinset, List.mem_cons] at ih ⊢
      exact Or.inr ih

private theorem within_support_from_start {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {s t : V} (p : H.Walk s t) :
    ∀ w ∈ p.support.toFinset, Within H (fun v => v ∈ p.support.toFinset) s w := by
  induction p with
  | nil =>
      intro w hw
      simp [SimpleGraph.Walk.support] at hw
      subst w
      exact .refl (by simp [SimpleGraph.Walk.support])
  | @cons a b c e q ih =>
      have hsub : q.support.toFinset ⊆ (SimpleGraph.Walk.cons e q).support.toFinset := by
        intro v hv
        change v ∈ (a :: q.support).toFinset
        simp only [List.mem_toFinset, List.mem_cons] at hv ⊢
        exact Or.inr hv
      have ha := support_start_mem (SimpleGraph.Walk.cons e q)
      intro w hw
      have hm : w = a ∨ w ∈ q.support.toFinset := by
        change w ∈ (a :: q.support).toFinset at hw
        simpa only [List.mem_toFinset, List.mem_cons] using hw
      rcases hm with heq | hq
      · subst w
        exact .refl ha
      · have hab : Within H
            (fun v => v ∈ (SimpleGraph.Walk.cons e q).support.toFinset) a b :=
          .step (.refl ha) e (hsub (support_start_mem q))
        exact hab.trans ((ih w hq).mono (fun _ hv => hsub hv))

private theorem split_off_start {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {s t : V} (p : H.Walk s t) (hst : s ≠ t) (hp : p.support.Nodup) :
    ∃ S : Finset V, {s} ∪ S = p.support.toFinset ∧ Disjoint {s} S ∧
      t ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, Within H (fun v => v ∈ S) a b) ∧
      ∃ v ∈ S, H.Adj s v := by
  revert hst hp
  cases p with
  | nil =>
      intro hst _
      exact (hst rfl).elim
  | cons e q =>
      intro _ hp
      change (_ :: q.support).Nodup at hp
      refine ⟨q.support.toFinset, ?_, ?_, support_end_mem q, ?_, ?_⟩
      · ext w
        change w ∈ ({_} : Finset V) ∪ q.support.toFinset ↔
          w ∈ (_ :: q.support).toFinset
        simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset, List.mem_cons]
      · refine Finset.disjoint_left.mpr ?_
        intro w hw hq
        have heq := Finset.mem_singleton.mp hw
        exact (List.nodup_cons.mp hp).1 (List.mem_toFinset.mp (heq ▸ hq))
      · intro x hx y hy
        exact (within_support_from_start q x hx).reverse.trans
          (within_support_from_start q y hy)
      · exact ⟨_, support_start_mem q, e⟩
theorem ordering_distinct_end_risks_or_safe_split : ∀ (G : Graph) (D U R : Finset (Fin G.n)) (z t : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let L := l.support.toFinset; let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let conn := fun S : Finset (Fin G.n) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun S S' : Finset (Fin G.n) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; let risk := fun (u e : Fin G.n) (i : Fin 6) => ¬ touch (C u) {e} ∧ ∃ a ∈ C u, ∃ b ∈ L, f b = i ∧ G.graph.Adj a b; z ≠ t → l.IsPath → U ⊆ N → f z = 2 → f t = 3 → (∀ w ∈ L, f w = 2 ∨ f w = 3) → (∃ u ∈ U, ∃ v ∈ U, C u ≠ C v ∧ risk u z 2 ∧ risk v t 3) ∨ ∃ J K : Finset (Fin G.n), J ∪ K = L ∧ Disjoint J K ∧ z ∈ J ∧ t ∈ K ∧ conn J ∧ conn K ∧ touch J K ∧ ∀ u ∈ U, (¬ touch (C u) J → ∀ a ∈ C u, ∀ b ∈ L, f b = 2 → ¬ G.graph.Adj a b) ∧ (¬ touch (C u) K → ∀ a ∈ C u, ∀ b ∈ L, f b = 3 → ¬ G.graph.Adj a b) := by
  intro G D U R z t l f L N C conn touch risk hzt hp _hU hz ht hcol
  by_cases hdistinct : ∃ u ∈ U, ∃ v ∈ U, C u ≠ C v ∧ risk u z 2 ∧ risk v t 3
  · exact Or.inl hdistinct
  right
  have protect {u e : Fin G.n} {i : Fin 6} {S : Finset (Fin G.n)}
      (he : e ∈ S) (hr : ¬ risk u e i) :
      ¬ touch (C u) S → ∀ a ∈ C u, ∀ b ∈ L, f b = i → ¬ G.graph.Adj a b := by
    intro hn a ha b hb hi hab
    apply hr
    refine ⟨?_, a, ha, b, hb, hi, hab⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    have hye : y = e := Finset.mem_singleton.mp hy
    refine hn ⟨x, hx, y, ?_, hxy⟩
    simpa only [hye] using he
  have single (x : Fin G.n) : conn {x} := by
    intro a ha b hb
    have hab : a = b :=
      (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    rw [← hab]
    exact .refl ha
  have onOther {S : Finset (Fin G.n)} {e : Fin G.n} {i : Fin 6}
      (hS : {e} ∪ S = L) (he : f e ≠ i) :
      ∀ b ∈ L, f b = i → b ∈ S := by
    intro b hb hi
    rw [← hS] at hb
    rcases Finset.mem_union.mp hb with hs | hs
    · have hbe : b = e := Finset.mem_singleton.mp hs
      rw [hbe] at hi
      exact (he hi).elim
    · exact hs
  have protectAll {u : Fin G.n} {i : Fin 6} {S : Finset (Fin G.n)}
      (hs : ∀ b ∈ L, f b = i → b ∈ S) :
      ¬ touch (C u) S → ∀ a ∈ C u, ∀ b ∈ L, f b = i → ¬ G.graph.Adj a b := by
    intro hn a ha b hb hi hab
    exact hn ⟨a, ha, b, hs b hb hi, hab⟩
  have hnd : l.support.Nodup := by
    first
    | exact hp.support_nodup
    | exact hp
    | exact SimpleGraph.Walk.isPath_def.mp hp
  by_cases hzr : ∃ u ∈ U, risk u z 2
  · by_cases htr : ∃ v ∈ U, risk v t 3
    · obtain ⟨u, hu, hru⟩ := hzr
      obtain ⟨v, hv, hrv⟩ := htr
      have huv : C u = C v := by
        by_contra hn
        exact hdistinct ⟨u, hu, v, hv, hn, hru, hrv⟩
      obtain ⟨J, K, hJK, hd, hzJ, htK, hJ, hK, hcontact, hP, hQ⟩ :=
        PaperFour.OrderingWalkSplitProtectsOneResidual.ordering_walk_split_protects_one_residual
          G (C u) z t l f hzt hp hz ht hcol
      refine ⟨J, K, hJK, hd, hzJ, htK, hJ, hK, hcontact, ?_⟩
      intro w hw
      by_cases heq : C w = C u
      · rw [heq]
        exact ⟨hP, hQ⟩
      · have hnz : ¬ risk w z 2 := by
          intro hr
          exact hdistinct ⟨w, hw, v, hv, fun h => heq (h.trans huv.symm), hr, hrv⟩
        have hnt : ¬ risk w t 3 := by
          intro hr
          exact hdistinct ⟨u, hu, w, hw, Ne.symm heq, hru, hr⟩
        exact ⟨protect hzJ hnz, protect htK hnt⟩
    · have hrev : l.reverse.support = l.support.reverse := by
        first
        | exact SimpleGraph.Walk.support_reverse l
        | simp
      have hrevnd : l.reverse.support.Nodup := by
        rw [hrev]
        first
        | exact hnd.reverse
        | simpa using hnd
        | exact List.nodup_reverse.mpr hnd
      have hrevL : l.reverse.support.toFinset = L := by
        change l.reverse.support.toFinset = l.support.toFinset
        rw [hrev]
        ext w
        simp
      obtain ⟨J, hJ, hd, hzJ, hconn, x, hx, htx⟩ :=
        split_off_start l.reverse hzt.symm hrevnd
      rw [hrevL] at hJ
      have htK : t ∈ ({t} : Finset (Fin G.n)) := by simp
      have hneq : f t ≠ (2 : Fin 6) := by
        simpa only [ht] using (show (3 : Fin 6) ≠ 2 by decide)
      refine ⟨J, {t}, (Finset.union_comm _ _).trans hJ, hd.symm,
        hzJ, htK, hconn, single t, ⟨x, hx, t, htK, htx.symm⟩, ?_⟩
      intro w hw
      exact ⟨protectAll (onOther hJ hneq), protect htK (fun hr => htr ⟨w, hw, hr⟩)⟩
  · obtain ⟨K, hK, hd, htK, hconn, x, hx, hzx⟩ := split_off_start l hzt hnd
    have hzJ : z ∈ ({z} : Finset (Fin G.n)) := by simp
    have hneq : f z ≠ (3 : Fin 6) := by
      simpa only [hz] using (show (2 : Fin 6) ≠ 3 by decide)
    refine ⟨{z}, K, hK, hd, hzJ, htK, single z, hconn, ⟨z, hzJ, x, hx, hzx⟩, ?_⟩
    intro w hw
    exact ⟨protect hzJ (fun hr => hzr ⟨w, hw, hr⟩), protectAll (onOther hK hneq)⟩

end PaperFour.OrderingDistinctEndRisksOrSafeSplit

#print axioms PaperFour.OrderingDistinctEndRisksOrSafeSplit.ordering_distinct_end_risks_or_safe_split
