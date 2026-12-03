module

public import Paper2.ExtHT2018.BranchObstructions

/-! Jump extraction when each clique is contained in a disk. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}
variable (M : Subdivision F G)

/-- The branch vertex, or the two segment ends, that may own a subdivision point. -/
inductive Carrier (x : V) : Set U → Prop
  | branch (u : U) : x = M.branch u → Carrier x {u}
  | segment {u v : U} (h : F.Adj u v) :
      x ∈ (M.path h).support → x ≠ M.branch u → x ≠ M.branch v → Carrier x {u, v}

theorem exists_carrier {x : V} (hx : x ∈ (M.image ⊤).verts) :
    ∃ A : Set U, M.Carrier x A := by
  by_cases hb : x ∈ range M.branch
  · obtain ⟨u, hu⟩ := hb
    exact ⟨{u}, .branch u hu.symm⟩
  · rcases hx with ⟨u, _, rfl⟩ | ⟨u, v, h, hp⟩
    · exact (hb ⟨u, rfl⟩).elim
    · exact ⟨{u, v}, .segment ((⊤ : F.Subgraph).adj_sub h) hp
        (fun h => hb ⟨u, h.symm⟩) (fun h => hb ⟨v, h.symm⟩)⟩

theorem Carrier.isClique {M : Subdivision F G} {x : V} {A : Set U} (h : M.Carrier x A) :
    F.IsClique A := by
  cases h with
  | branch u _ =>
    rintro a (rfl : a = u) b (rfl : b = a) hne
    exact (hne rfl).elim
  | @segment u v huv _ _ _ =>
    intro a ha b hb hne
    change a = u ∨ a = v at ha
    change b = u ∨ b = v at hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> subst a <;> subst b
    · exact (hne rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hne rfl).elim

theorem Carrier.unique {M : Subdivision F G} {x : V} {A B : Set U}
    (hA : M.Carrier x A) (hB : M.Carrier x B) : A = B := by
  cases hA with
  | branch a ha =>
    subst x
    cases hB with
    | branch b he => rw [M.branch.injective he]
    | segment hab hx h1 h2 =>
      rcases M.no_inner_branch hab a hx with rfl | rfl
      · exact (h1 rfl).elim
      · exact (h2 rfl).elim
  | @segment a b hab hp hxa hxb =>
    cases hB with
    | branch w hw =>
      subst x
      rcases M.no_inner_branch hab w hp with rfl | rfl
      · exact (hxa rfl).elim
      · exact (hxb rfl).elim
    | @segment c d hcd hq hxc hxd =>
      have he : s(a,b) = s(c,d) := by
        by_contra hn
        obtain ⟨v,hv,hv',_⟩ := M.disjoint_paths hab hcd hn x hp hq
        exact hv'.elim (fun h => hxa (hv.trans (congrArg M.branch h)))
          (fun h => hxb (hv.trans (congrArg M.branch h)))
      rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · ext z
        simp [or_comm]

private theorem Carrier.mem_image {M : Subdivision F G} {x : V} {A : Set U} (h : M.Carrier x A)
    {C : F.Subgraph} (hv : A ⊆ C.verts)
    (he : ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj a b) : x ∈ (M.image C).verts := by
  cases h with
  | branch u hx => exact Or.inl ⟨u, hv rfl, hx.symm⟩
  | @segment u v huv hx _ _ =>
    exact Or.inr ⟨u, v, he u (Or.inl rfl) v (Or.inr rfl) huv, hx⟩

private theorem Carrier.subset_of_mem_image {M : Subdivision F G} {x : V} {A : Set U}
    (h : M.Carrier x A) {C : F.Subgraph} (hx : x ∈ (M.image C).verts) : A ⊆ C.verts := by
  cases h with
  | branch u hxu =>
    rw [hxu] at hx
    apply singleton_subset_iff.mpr
    rcases hx with ⟨v, hv, he⟩ | ⟨a, b, hab, hp⟩
    · exact M.branch.injective he ▸ hv
    · rcases M.no_inner_branch (C.adj_sub hab) u hp with rfl | rfl
      · exact hab.fst_mem
      · exact hab.snd_mem
  | @segment a b hab hp hxa hxb =>
    rcases hx with ⟨c, _, rfl⟩ | ⟨c, d, hcd, hq⟩
    · rcases M.no_inner_branch hab c hp with rfl | rfl
      · exact (hxa rfl).elim
      · exact (hxb rfl).elim
    · have he : s(a, b) = s(c, d) := by
        by_contra hne
        obtain ⟨u, hxu, hu, _⟩ := M.disjoint_paths hab (C.adj_sub hcd) hne x hp hq
        exact hu.elim (fun h => hxa (h ▸ hxu)) (fun h => hxb (h ▸ hxu))
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact insert_subset hcd.fst_mem (singleton_subset_iff.mpr hcd.snd_mem)
      · exact insert_subset hcd.snd_mem (singleton_subset_iff.mpr hcd.fst_mem)

/-- In a disk system given by cliques, with every clique covered by a disk,
pairwise confluence of subdivision vertices suffices for a common disk. -/
theorem exists_disk_of_pairwise_confluent {D : Disks F}
    (hfaces : ∀ C ∈ D, F.IsClique C.verts)
    (hclique : ∀ A : Set U, F.IsClique A →
      ∃ C ∈ D, A ⊆ C.verts ∧ ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj a b)
    {S : Set V} (hS : S ⊆ (M.image ⊤).verts)
    (hpair : S.Pairwise (Confluent (M.image '' D))) :
    ∃ C ∈ D, S ⊆ (M.image C).verts := by
  classical
  let A : Set U := {u | ∃ x ∈ S, ∃ B, M.Carrier x B ∧ u ∈ B}
  have hc : F.IsClique A := by
    rintro u ⟨x, hx, B, hB, hu⟩ v ⟨y, hy, B', hB', hv⟩ huv
    have hxy : Confluent (M.image '' D) x y := by
      by_cases he : x = y
      · subst y
        obtain ⟨C, hC, hcv, hce⟩ := hclique B hB.isClique
        have hxC := hB.mem_image hcv hce
        exact ⟨M.image C, mem_image_of_mem _ hC, hxC, hxC⟩
      · exact hpair hx hy he
    obtain ⟨_, ⟨C, hC, rfl⟩, hxC, hyC⟩ := hxy
    exact hfaces C hC (hB.subset_of_mem_image hxC hu) (hB'.subset_of_mem_image hyC hv) huv
  obtain ⟨C, hC, hcv, hce⟩ := hclique A hc
  refine ⟨C, hC, ?_⟩
  intro x hx
  obtain ⟨B, hB⟩ := M.exists_carrier (hS hx)
  have hBA : B ⊆ A := fun _ hu => ⟨x, hx, B, hB, hu⟩
  exact hB.mem_image (hBA.trans hcv) (fun a ha b hb => hce a (hBA ha) b (hBA hb))

/-- If a point is outside a clique disk and its carrier together with
that disk cannot form a clique, some branch on the disk is nonconfluent
with the point. -/
theorem exists_nonconfluent_branch_of_outside {D : Disks F} {C : F.Subgraph}
    (hC : C ∈ D) (hind : ∀ a ∈ C.verts, ∀ b ∈ C.verts, F.Adj a b → C.Adj a b)
    (hfaces : ∀ P ∈ D, F.IsClique P.verts)
    (hmax : ∀ w ∉ C.verts, ¬ F.IsClique (insert w C.verts))
    {y : V} (hy : y ∈ (M.image ⊤).verts) (hout : y ∉ (M.image C).verts) :
    ∃ u ∈ C.verts, ¬ Confluent (M.image '' D) (M.branch u) y := by
  obtain ⟨A, hA⟩ := M.exists_carrier hy
  have hOutside : ∃ w ∈ A, w ∉ C.verts := by
    by_contra! h
    exact hout (hA.mem_image h (fun a ha b hb hab => hind a (h a ha) b (h b hb) hab))
  obtain ⟨w, hw, hwout⟩ := hOutside
  by_contra! hn
  apply hmax w hwout
  have hadj {u : U} (hu : u ∈ C.verts) : F.Adj u w := by
    obtain ⟨_, ⟨P, hP, rfl⟩, huP, hyP⟩ := hn u hu
    have hsub := (Carrier.branch u (M := M) rfl).subset_of_mem_image huP
    exact hfaces P hP (hsub rfl) (hA.subset_of_mem_image hyP hw)
      (fun e => hwout (e ▸ hu))
  rintro a (rfl | ha) b (rfl | hb) hne
  · exact (hne rfl).elim
  · exact (hadj hb).symm
  · exact hadj ha
  · exact hfaces C hC ha hb hne

private theorem Carrier.mem_bag [LinearOrder U] {M : Subdivision F G}
    {x : V} {A : Set U} (h : M.Carrier x A)
    (N : MinorModel F G) (hroot : ∀ u, M.branch u ∈ N.bag u)
    (hsegment : ∀ ⦃u v⦄ (h : F.Adj u v), u < v → ∀ z ∈ (M.path h).support,
      z ≠ M.branch v → z ∈ N.bag u)
    {u : U} (hu : u ∈ A) (hfirst : ∀ v ∈ A, u ≠ v → u < v) : x ∈ N.bag u := by
  cases h with
  | branch v hx =>
    obtain rfl : u = v := hu
    exact hx.symm ▸ hroot u
  | @segment a b hab hx hxa hxb =>
    rcases hu with (rfl : u = a) | (rfl : u = b)
    · exact hsegment hab (hfirst b (Or.inr rfl) hab.ne) x hx hxb
    · apply hsegment hab.symm (hfirst a (Or.inl rfl) hab.ne.symm) x _ hxa
      rwa [M.reverse hab, Walk.support_reverse, List.mem_reverse]

/-- Choose the two nonadjacent carrier ends as branch owners and use
the clean walk for their extra contact. -/
theorem isMinor_addEdge_of_carriers [Finite U] {x y : V} {A B : Set U}
    (hA : M.Carrier x A) (hB : M.Carrier y B) {u v : U} (hu : u ∈ A) (hv : v ∈ B)
    (huv : u ≠ v) (hnonadj : ¬ F.Adj u v) (hxy : x ≠ y) (p : G.Walk x y)
    (hpath : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x) :
    IsMinor (addEdge F u v) G := by
  classical
  let label := Finite.equivFin U
  let priority (w : U) : ℕ := if w = u ∨ w = v then 0 else Nat.card U
  let sort (w : U) : ℕ := priority w + (label w).val
  have sort_inj : Function.Injective sort := by
    intro a b he
    have ha := (label a).isLt
    have hb := (label b).isLt
    change priority a + (label a).val = priority b + (label b).val at he
    apply label.injective
    apply Fin.ext
    by_cases ha' : a = u ∨ a = v <;> by_cases hb' : b = u ∨ b = v <;>
      simp only [priority, ha', hb', ite_true, ite_false] at he <;> omega
  let _ : LinearOrder U := LinearOrder.lift' sort sort_inj
  have first {a b : U} (ha : a = u ∨ a = v) (hb : ¬ (b = u ∨ b = v)) : a < b := by
    change sort a < sort b
    have h := (label a).isLt
    simp only [sort, priority, ha, hb, ite_true, ite_false]
    omega
  obtain ⟨N, hN, hsegment⟩ := M.exists_minorModel_ordered
  have hNx : x ∈ N.bag u := hA.mem_bag N (fun w => (hN w).1) hsegment hu (by
    intro w hw hne
    refine first (Or.inl rfl) ?_
    rintro (he | he)
    · exact hne he.symm
    · exact hnonadj (hA.isClique hu (he ▸ hw) huv))
  have hNy : y ∈ N.bag v := hB.mem_bag N (fun w => (hN w).1) hsegment hv (by
    intro w hw hne
    refine first (Or.inr rfl) ?_
    rintro (he | he)
    · exact hnonadj (hB.isClique (he ▸ hw) hv huv)
    · exact hne he.symm)
  have havoid (i : U) (hi : i ≠ u) :
      Disjoint {z | z ∈ p.dropLast.support} (N.bag i) := by
    rw [Set.disjoint_left]
    intro z hz hzi
    have he := hpath z hz ((hN i).2 hzi)
    exact Set.disjoint_left.mp (N.disjoint hi) (he ▸ hzi) hNx
  obtain ⟨N', _⟩ := exists_minorModel_addEdgeAlong N hNx hNy hxy p havoid
  exact ⟨N'⟩

/-- If the disks are cliques and every clique is contained with its edges
in a disk, a jump at any two points of a subdivision gives a type 1
enlargement of the base graph. The endpoints may lie inside segments. -/
theorem enlargement_of_jump_of_clique_disks [Finite U] {D : Disks F}
    (hfaces : ∀ C ∈ D, F.IsClique C.verts)
    (hclique : ∀ A : Set U, F.IsClique A →
      ∃ C ∈ D, A ⊆ C.verts ∧ ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj a b)
    {x y : V} (hx : x ∈ (M.image ⊤).verts) (hy : y ∈ (M.image ⊤).verts)
    (hxy : x ≠ y) (p : G.Walk x y)
    (hpath : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x)
    (hjump : ¬ Confluent (M.image '' D) x y) :
    ∃ (W : Type) (E : SimpleGraph W), Enlargement D E ∧ IsMinor E G := by
  classical
  obtain ⟨A, hA⟩ := M.exists_carrier hx
  obtain ⟨B, hB⟩ := M.exists_carrier hy
  have hgap : ∃ u ∈ A, ∃ v ∈ B, u ≠ v ∧ ¬ F.Adj u v := by
    by_contra! hgap
    have hc : F.IsClique (A ∪ B) := by
      rintro a (ha | ha) b (hb | hb) hab
      · exact hA.isClique ha hb hab
      · exact hgap a ha b hb hab
      · exact (hgap b hb a ha hab.symm).symm
      · exact hB.isClique ha hb hab
    obtain ⟨C, hC, hcv, hce⟩ := hclique (A ∪ B) hc
    exact hjump ⟨M.image C, mem_image_of_mem _ hC,
      hA.mem_image (fun {_} h => hcv (Or.inl h))
        (fun a ha b hb => hce a (Or.inl ha) b (Or.inl hb)),
      hB.mem_image (fun {_} h => hcv (Or.inr h))
        (fun a ha b hb => hce a (Or.inr ha) b (Or.inr hb))⟩
  obtain ⟨u, hu, v, hv, huv, hnonadj⟩ := hgap
  have hminor := M.isMinor_addEdge_of_carriers hA hB hu hv huv hnonadj hxy p hpath
  have hnc : ¬ Confluent D u v := fun ⟨C, hC, hCu, hCv⟩ =>
    hnonadj (hfaces C hC hCu hCv huv)
  exact ⟨U, addEdge F u v, .jump u v huv hnc, hminor⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
