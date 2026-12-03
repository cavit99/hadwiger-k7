module

public import Paper2.ExtHT2018.TreeCut

/-! The first and last edges of a path in a tree isolate its endpoints
from a connected middle region. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} {T : SimpleGraph V}

private theorem walk_stays_at_cut {A : Set V} {u v : V}
    (hcut : ∀ ⦃s t⦄, s ∈ A → t ∉ A → T.Adj s t → s = u ∧ t = v)
    {a b : V} (p : T.Walk a b) (ha : a ∈ A) (hv : v ∉ p.support) : b ∈ A := by
  by_contra hb
  obtain ⟨s,hs,t,ht,h,he⟩ := crossing_edge_of_walk (C := Aᶜ) p
    (fun ha' => ha' ha) hb
  have h' := hcut (not_not.mp hs) ht h
  exact hv (h'.2 ▸ p.snd_mem_support_of_mem_edges he)

private theorem connected_inter_in_tree (hT : T.IsAcyclic) {A B : Set V}
    (hA : (T.induce A).Connected) (hB : (T.induce B).Connected) (hne : (A ∩ B).Nonempty) :
    (T.induce (A ∩ B)).Connected := by
  rw [connected_iff]
  refine ⟨?_,hne.to_subtype⟩
  intro a b
  obtain ⟨p,hp⟩ := hA.exists_isPath ⟨a.val,a.property.1⟩ ⟨b.val,b.property.1⟩
  obtain ⟨q,hq⟩ := hB.exists_isPath ⟨a.val,a.property.2⟩ ⟨b.val,b.property.2⟩
  let i := (Embedding.induce A : T.induce A ↪g T)
  let j := (Embedding.induce B : T.induce B ↪g T)
  let p' : T.Path a.val b.val := ⟨p.map i.toHom,hp.map i.injective⟩
  let q' : T.Path a.val b.val := ⟨q.map j.toHom,hq.map j.injective⟩
  have := hT.subsingleton_path a.val b.val
  have he : p' = q' := Subsingleton.elim _ _
  have hsub : ∀ z ∈ p'.val.support, z ∈ A ∩ B := by
    intro z hz
    have hpz : z ∈ (p.map i.toHom).support := hz
    have hqz : z ∈ (q.map j.toHom).support := by
      change z ∈ q'.val.support
      exact he ▸ hz
    rw [Walk.support_map] at hpz hqz
    obtain ⟨s,_,hs⟩ := List.mem_map.mp hpz
    obtain ⟨t,_,ht⟩ := List.mem_map.mp hqz
    exact ⟨(show s.val = z from hs) ▸ s.property,(show t.val = z from ht) ▸ t.property⟩
  exact (p'.val.induce (A ∩ B) hsub).reachable

/-- The outer sides at the first and last edges of a nontrivial path
are disjoint, and their complement is connected. -/
theorem tree_cuts_at_nonadjacent_vertices (hT : T.IsTree) {x y : V}
    (hxy : x ≠ y) (hn : ¬ T.Adj x y) :
    ∃ (A B : Set V) (r t : V),
      x ∈ A ∧ y ∈ B ∧ r ∉ A ∪ B ∧ t ∉ A ∪ B ∧ Disjoint A B ∧
      (T.induce A).Connected ∧ (T.induce B).Connected ∧ (T.induce (A ∪ B)ᶜ).Connected ∧
      T.Adj x r ∧ T.Adj y t ∧
      (∀ ⦃a b⦄, a ∈ A → b ∉ A → T.Adj a b → a = x ∧ b = r) ∧
      (∀ ⦃a b⦄, a ∈ B → b ∉ B → T.Adj a b → a = y ∧ b = t) := by
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath x y
  have hnil : ¬p.Nil := Walk.not_nil_of_ne hxy
  let r := p.snd
  let t := p.penultimate
  have hxr : T.Adj x r := p.adj_snd hnil
  have hty : T.Adj y t := (p.adj_penultimate hnil).symm
  have hrn : r ≠ y := fun h => hn (h ▸ hxr)
  obtain ⟨A,hxA,hrA,hAc,hAc',hAcut⟩ := tree_cut_of_edge hT hxr
  obtain ⟨B,hyB,htB,hBc,hBc',hBcut⟩ := tree_cut_of_edge hT hty
  have hxTail : x ∉ p.tail.support := by
    have h := hp.support_nodup
    rw [← Walk.cons_support_tail hnil] at h
    exact (List.nodup_cons.mp h).1
  have hyLast : y ∉ p.dropLast.support := by
    have h := hp.support_nodup
    rw [← Walk.support_dropLast_concat hnil,List.nodup_append'] at h
    exact fun hn => List.disjoint_left.mp h.2.2 hn (List.Mem.head [])
  have stayA {a : V} (q : T.Walk r a) (hq : x ∉ q.support) : a ∉ A :=
    walk_stays_at_cut (A := Aᶜ)
      (fun {_ _} hs ht he => (hAcut (not_not.mp ht) hs he.symm).symm) q hrA hq
  have stayB {a : V} (q : T.Walk t a) (hq : y ∉ q.support) : a ∉ B :=
    walk_stays_at_cut (A := Bᶜ)
      (fun {_ _} hs ht he => (hBcut (not_not.mp ht) hs he.symm).symm) q htB hq
  have hxB : x ∉ B := by
    apply stayB p.dropLast.reverse
    rwa [Walk.support_reverse,List.mem_reverse]
  let q := p.tail.dropLast
  have htail : ¬p.tail.Nil := Walk.not_nil_of_ne hrn
  have hq : p.tail.penultimate = t := by
    dsimp [t]
    cases p with
    | nil => exact (hnil Walk.Nil.nil).elim
    | cons h w =>
      have hnw : ¬w.Nil := by
        intro hnw
        apply htail
        rw [Walk.tail_cons]
        exact (Walk.nil_copy _ _).mpr hnw
      rw [Walk.penultimate_cons_of_not_nil _ _ hnw]
      simp [Walk.penultimate,Walk.tail_cons]
  have hq₁ : x ∉ q.support := by
    intro h
    exact hxTail ((Walk.support_dropLast_concat htail) ▸ List.mem_append_left _ h)
  have hq₂ : y ∉ q.support := by
    have hs := (hp.tail).support_nodup
    rw [← Walk.support_dropLast_concat htail,List.nodup_append'] at hs
    exact fun hn => List.disjoint_left.mp hs.2.2 hn (List.Mem.head [])
  have htA : t ∉ A := hq ▸ stayA q hq₁
  have hrB : r ∉ B := by
    exact stayB (q.reverse.copy hq rfl) (by simpa [Walk.support_reverse] using hq₂)
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro a ha
    have hstay {s t : A} (w : (T.induce A).Walk s t) (hs : s.val ∉ B) : t.val ∉ B := by
      induction w with
      | nil => exact hs
      | @cons s u t h w ih =>
        apply ih
        intro hu
        exact htA ((hBcut hu hs h.symm).2 ▸ s.property)
    obtain ⟨w⟩ := hAc.preconnected ⟨x,hxA⟩ ⟨a,ha⟩
    exact hstay w hxB
  have hmid : (T.induce (A ∪ B)ᶜ).Connected := by
    rw [Set.compl_union]
    exact connected_inter_in_tree hT.2 hAc' hBc' ⟨r,hrA,hrB⟩
  exact ⟨A,B,r,t,hxA,hyB,fun h => h.elim hrA hrB,fun h => h.elim htA htB,
    hdisj,hAc,hBc,hmid,hxr,hty,hAcut,hBcut⟩

end Paper2.Surfaces.HegdeThomas
