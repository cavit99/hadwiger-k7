module

public import Paper2.ExtHT2018.BranchTrees
public import Paper2.ExtHT2018.MinorContacts

/-! Lifting branch trees to a subdivision, or refining a bag by a split. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
variable {M : MinorModel F G} (P : MinorContacts M)

/-- Paths from one branch vertex to the selected contacts inside its bag. -/
structure BranchArms (v : U) where
  centre : V
  mem_bag : centre ∈ M.bag v
  path : ∀ ⦃u⦄ (h : F.Adj v u), G.Walk centre (P.terminal h)
  isPath : ∀ ⦃u⦄ (h : F.Adj v u), (path h).IsPath
  owned : ∀ ⦃u⦄ (h : F.Adj v u), ∀ x ∈ (path h).support, x ∈ M.bag v
  intersection : ∀ ⦃u w⦄ (h : F.Adj v u) (h' : F.Adj v w), u ≠ w →
    ∀ x ∈ (path h).support, x ∈ (path h').support → x = centre

namespace BranchArms

variable {P} (A : ∀ v, BranchArms P v)

private def joined {u v : U} (h : F.Adj u v) : G.Walk (A u).centre (A v).centre :=
  ((A u).path h).append ((P.adj h).toWalk.append ((A v).path h.symm).reverse)

private theorem mem_joined {u v : U} (h : F.Adj u v) (x : V) :
    x ∈ (joined A h).support ↔
      x ∈ ((A u).path h).support ∨ x ∈ ((A v).path h.symm).support := by
  simp only [joined, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse,
    Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false]
  have h₁ : x = P.terminal h → x ∈ ((A u).path h).support :=
    fun he => he.symm ▸ ((A u).path h).end_mem_support
  have h₂ : x = P.terminal h.symm → x ∈ ((A v).path h.symm).support :=
    fun he => he.symm ▸ ((A v).path h.symm).end_mem_support
  tauto

private theorem isPath_joined {u v : U} (h : F.Adj u v) : (joined A h).IsPath := by
  let l := (A u).path h
  let r := ((A v).path h.symm).reverse
  have hdisj : l.support.Disjoint r.support := by
    intro x hx hy
    rw [Walk.support_reverse, List.mem_reverse] at hy
    exact Set.disjoint_left.mp (M.disjoint h.ne) ((A u).owned h x hx) ((A v).owned h.symm x hy)
  have hn : P.terminal h.symm ∉ l.support := fun hm => hdisj hm r.start_mem_support
  have hpath := ((A u).isPath h).concat hn (P.adj h)
  have htail : (P.terminal h.symm) ∉ r.support.tail := by
    have hn := ((A v).isPath h.symm).reverse.support_nodup
    change r.support.Nodup at hn
    rw [← r.cons_map_snd_darts, List.nodup_cons] at hn
    rw [← r.map_snd_darts]
    exact hn.1
  have hs : (l.concat (P.adj h)).support.Disjoint r.support.tail := by
    intro x hx hy
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun h => hdisj h (List.mem_of_mem_tail hy)) (fun h => htail (h ▸ hy))
  change (l.append ((P.adj h).toWalk.append r)).IsPath
  rw [Walk.append_assoc]
  change ((l.concat (P.adj h)).append r).IsPath
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  exact ⟨hpath.support_nodup, ((A v).isPath h.symm).reverse.support_nodup.tail, hs⟩

private theorem eq_of_mem_owned {a b : U} {x : V}
    (ha : x ∈ M.bag a) (hb : x ∈ M.bag b) : a = b := by
  by_contra h
  exact Set.disjoint_left.mp (M.disjoint h) ha hb

private theorem common_centre {a b c d : U} (hab : F.Adj a b) (hcd : F.Adj c d)
    (hd : s(a, b) ≠ s(c, d)) {x : V}
    (hx : x ∈ ((A a).path hab).support) (hy : x ∈ ((A c).path hcd).support) :
    a = c ∧ x = (A a).centre := by
  have h := eq_of_mem_owned ((A a).owned hab x hx) ((A c).owned hcd x hy)
  subst c
  exact ⟨rfl, (A a).intersection hab hcd (fun he => hd (he ▸ rfl)) x hx hy⟩

private def toSubdivision : Subdivision F G where
  branch := ⟨fun v => (A v).centre, fun a b h => by
    change (A a).centre = (A b).centre at h
    exact eq_of_mem_owned (A a).mem_bag (h.symm ▸ (A b).mem_bag)⟩
  path := fun {_ _} h => joined A h
  isPath := fun {_ _} h => isPath_joined A h
  reverse := by
    intro u v h
    simp only [joined, Walk.reverse_append, Walk.reverse_toWalk, Walk.reverse_reverse]
    exact Walk.append_assoc _ _ _
  no_inner_branch := by
    intro u v h w hw
    rcases (mem_joined A h _).mp hw with ha | hb
    · exact Or.inl (eq_of_mem_owned (A w).mem_bag ((A u).owned h _ ha))
    · exact Or.inr (eq_of_mem_owned (A w).mem_bag ((A v).owned h.symm _ hb))
  disjoint_paths := by
    intro u v x y h h' hd z hz hz'
    rcases (mem_joined A h z).mp hz with hzu | hzv <;>
      rcases (mem_joined A h' z).mp hz' with hzx | hzy
    · obtain ⟨he, hc⟩ := common_centre A h h' hd hzu hzx
      exact ⟨u, hc, Or.inl rfl, Or.inl he⟩
    · obtain ⟨he, hc⟩ := common_centre A h h'.symm (fun h => hd (h.trans Sym2.eq_swap)) hzu hzy
      exact ⟨u, hc, Or.inl rfl, Or.inr he⟩
    · obtain ⟨he, hc⟩ := common_centre A h.symm h' (fun h => hd (Sym2.eq_swap.trans h)) hzv hzx
      exact ⟨v, hc, Or.inr rfl, Or.inl he⟩
    · obtain ⟨he, hc⟩ := common_centre A h.symm h'.symm
        (fun h => hd (Sym2.eq_swap.trans (h.trans Sym2.eq_swap))) hzv hzy
      exact ⟨v, hc, Or.inr rfl, Or.inr he⟩

include A in
/-- Combining the arms on the two ends of each marked host edge gives a
subdivision. -/
theorem exists_subdivision : Nonempty (Subdivision F G) := ⟨toSubdivision A⟩

end BranchArms

private theorem connected_induce_image_of_le {B : Set V} {T : SimpleGraph B}
    (hle : T ≤ G.induce B) {L : Set B} (hL : (T.induce L).Connected) :
    (G.induce (Subtype.val '' L)).Connected := by
  let f : T.induce L →g G.induce (Subtype.val '' L) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun {_ _} h => hle h⟩
  apply hL.map f
  rintro ⟨x, y, hy, rfl⟩
  exact ⟨⟨y, hy⟩, rfl⟩

private theorem terminalSide_image {v : U} (L : Set (M.bag v)) :
    P.terminalSide v (Subtype.val '' L) =
      (Subtype.val : F.neighborSet v → U) '' {i | (⟨P.terminal i.property, P.mem_bag i.property⟩ : M.bag v) ∈ L} := by
  ext u
  constructor
  · rintro ⟨h, w, hw, hwu⟩
    have he : w = ⟨P.terminal h, P.mem_bag h⟩ := Subtype.ext hwu
    exact ⟨⟨u, h⟩, show ⟨P.terminal h, P.mem_bag h⟩ ∈ L from he ▸ hw, rfl⟩
  · rintro ⟨⟨_, h⟩, hw, rfl⟩
    exact ⟨h, ⟨⟨P.terminal h, P.mem_bag h⟩, hw, rfl⟩⟩

/-- At a vertex of a minor model, either split its bag into two connected
parts or choose the disjoint arms needed for a subdivision. -/
theorem MinorContacts.split_or_arms [Finite U] [Finite V] (v : U) :
    (∃ S : Split F v, IsMinor S.graph G) ∨ Nonempty (BranchArms P v) := by
  obtain ⟨T, hle, hT⟩ := (M.connected v).exists_isTree_le
  let port (i : F.neighborSet v) : M.bag v := ⟨P.terminal i.property, P.mem_bag i.property⟩
  rcases tree_contact_split_or_arms hT port with ⟨a, b, hab, ha, hb⟩ | ⟨c, arm, hp, hi⟩
  · apply Or.inl
    let L := treeShore T b a
    let R := treeShore T a b
    have hd := disjoint_image_of_injective Subtype.val_injective (treeShore_disjoint hT hab)
    have hcover : Subtype.val '' L ∪ Subtype.val '' R = M.bag v := by
      rw [← image_union, show L ∪ R = univ from treeShore_cover hT.connected a b, image_univ]
      exact Subtype.range_coe
    have hlink : ∃ x ∈ Subtype.val '' L, ∃ y ∈ Subtype.val '' R, G.Adj x y :=
      ⟨a.val, ⟨a, Reachable.rfl, rfl⟩, b.val, ⟨b, Reachable.rfl, rfl⟩, hle hab⟩
    have hmark (D : Set (M.bag v)) :
        (P.terminalSide v (Subtype.val '' D)).ncard = {i | port i ∈ D}.ncard := by
      rw [terminalSide_image P D, Set.ncard_image_of_injective _ Subtype.val_injective]
    obtain ⟨S, _, hS⟩ := P.exists_split_minor v hd hcover
      (connected_induce_image_of_le hle (treeShore_connected T b a))
      (connected_induce_image_of_le hle (treeShore_connected T a b)) hlink
      ((hmark L).symm ▸ ha) ((hmark R).symm ▸ hb)
    exact ⟨S, hS⟩
  · apply Or.inr
    let f : T →g G := ⟨Subtype.val, fun {_ _} h => hle h⟩
    have hf : Function.Injective f := Subtype.val_injective
    have hm (i : F.neighborSet v) : (Walk.map f (arm i)).support = (arm i).support.map Subtype.val :=
      (arm i).support_map f
    refine ⟨{
      centre := c.val
      mem_bag := c.property
      path := fun {u} h => (arm ⟨u, h⟩).map f
      isPath := fun {u} h => (hp ⟨u, h⟩).map hf
      owned := ?_
      intersection := ?_ }⟩
    · intro u h x hx
      change x ∈ (Walk.map f (arm ⟨u, h⟩)).support at hx
      rw [hm ⟨u, h⟩, List.mem_map] at hx
      obtain ⟨z, _, rfl⟩ := hx
      exact z.property
    · intro u w h h' huw x hx hx'
      change x ∈ (Walk.map f (arm ⟨u, h⟩)).support at hx
      change x ∈ (Walk.map f (arm ⟨w, h'⟩)).support at hx'
      rw [hm ⟨u, h⟩, List.mem_map] at hx
      rw [hm ⟨w, h'⟩, List.mem_map] at hx'
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, he⟩ := hx'
      have hab : b = a := Subtype.ext he
      subst b
      exact congrArg Subtype.val (hi ⟨u, h⟩ ⟨w, h'⟩ (fun he => huw (congrArg Subtype.val he)) a ha hb)

end Paper2.Surfaces.HegdeThomas
