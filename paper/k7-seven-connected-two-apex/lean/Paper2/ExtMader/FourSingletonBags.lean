module

public import Paper2.ExtMader.FourMatchingPaths
public import Paper2.ExtMader.SingletonBags

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private def TriangleOrMatching (A : FourRoots → FourRoots → Prop) : Prop :=
  ∃ σ : Equiv.Perm FourRoots,
    (∀ i j, i ≠ (true,true) → j ≠ (true,true) → i ≠ j → A (σ i) (σ j)) ∨
      ∀ b, A (σ (b,false)) (σ (b,true))

private theorem triangle_edges {r : FourRoots → V}
    (h₁ : G.Adj (r (false,false)) (r (false,true)))
    (h₂ : G.Adj (r (false,false)) (r (true,false)))
    (h₃ : G.Adj (r (false,true)) (r (true,false))) :
    ∀ i j, i ≠ (true,true) → j ≠ (true,true) → i ≠ j → G.Adj (r i) (r j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ hi hj hn
  cases a <;> cases b <;> cases c <;> cases d
  all_goals
    first
    | exact (hi rfl).elim
    | exact (hj rfl).elim
    | exact (hn rfl).elim
    | exact h₁
    | exact h₂
    | exact h₃
    | exact h₁.symm
    | exact h₂.symm
    | exact h₃.symm

private theorem triangle_or_matching (r : FourRoots → V)
    (h : ∀ i j l : FourRoots, i ≠ j → i ≠ l → j ≠ l →
      G.Adj (r i) (r j) ∨ G.Adj (r i) (r l) ∨ G.Adj (r j) (r l)) :
    TriangleOrMatching (fun i j => G.Adj (r i) (r j)) := by
  classical
  let a : FourRoots := (false,false)
  let b : FourRoots := (false,true)
  let d : FourRoots := (true,false)
  let e : FourRoots := (true,true)
  have hex : ∃ i j, G.Adj (r i) (r j) := by
    rcases h a b d (by decide) (by decide) (by decide) with h | h | h
    · exact ⟨a,b,h⟩
    · exact ⟨a,d,h⟩
    · exact ⟨b,d,h⟩
  obtain ⟨i,j,hij⟩ := hex
  have hn : i ≠ j := fun he => hij.ne (congrArg r he)
  have hsource : Function.Injective (![a,b] : Fin 2 → FourRoots) := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [a,b]
  have htarget : Function.Injective (![i,j] : Fin 2 → FourRoots) := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hsource htarget
  let R := r ∘ σ
  have h₁ : σ a = i := hσ 0
  have h₂ : σ b = j := hσ 1
  have hab : G.Adj (R a) (R b) := by change G.Adj (r (σ a)) (r (σ b)); rwa [h₁,h₂]
  by_cases hde : G.Adj (R d) (R e)
  · refine ⟨σ,Or.inr ?_⟩
    intro row
    cases row
    · exact hab
    · exact hde
  · have ha : G.Adj (R a) (R d) ∨ G.Adj (R a) (R e) :=
      (h (σ a) (σ d) (σ e) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide))).elim Or.inl (fun h => h.elim Or.inr (fun hd => (hde hd).elim))
    have hb : G.Adj (R b) (R d) ∨ G.Adj (R b) (R e) :=
      (h (σ b) (σ d) (σ e) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        (σ.injective.ne (by decide))).elim Or.inl (fun h => h.elim Or.inr (fun hd => (hde hd).elim))
    rcases ha with had | hae <;> rcases hb with hbd | hbe
    · exact ⟨σ,Or.inl (triangle_edges hab had hbd)⟩
    · let π := Equiv.swap b d
      refine ⟨π.trans σ,Or.inr ?_⟩
      intro row
      cases row
      · change G.Adj (R (π a)) (R (π b))
        simpa [π,Equiv.swap_apply_of_ne_of_ne (show a ≠ b by decide) (show a ≠ d by decide)] using had
      · change G.Adj (R (π d)) (R (π e))
        simpa [π,Equiv.swap_apply_of_ne_of_ne (show e ≠ b by decide) (show e ≠ d by decide)] using hbe
    · let π := Equiv.swap b e
      refine ⟨π.trans σ,Or.inr ?_⟩
      intro row
      cases row
      · change G.Adj (R (π a)) (R (π b))
        simpa [π,Equiv.swap_apply_of_ne_of_ne (show a ≠ b by decide) (show a ≠ e by decide)] using hae
      · change G.Adj (R (π d)) (R (π e))
        simpa [π,Equiv.swap_apply_of_ne_of_ne (show d ≠ b by decide) (show d ≠ e by decide)] using hbd.symm
    · let π := Equiv.swap d e
      let R' := R ∘ π
      have hpa : π a = a := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hpb : π b = b := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hpd : π d = e := Equiv.swap_apply_left _ _
      have hab' : G.Adj (R' a) (R' b) := by change G.Adj (R (π a)) (R (π b)); rwa [hpa,hpb]
      have had' : G.Adj (R' a) (R' d) := by change G.Adj (R (π a)) (R (π d)); rwa [hpa,hpd]
      have hbd' : G.Adj (R' b) (R' d) := by change G.Adj (R (π b)) (R (π d)); rwa [hpb,hpd]
      exact ⟨π.trans σ,Or.inl (triangle_edges hab' had' hbd')⟩

private theorem rooted_minor_of_triangle {r : FourRoots → V} (c : G.Coloring (Fin k))
    (hr : Function.Injective (c ∘ r))
    (htri : ∀ i j, i ≠ (true,true) → j ≠ (true,true) → i ≠ j → G.Adj (r i) (r j))
    (hpath : ∀ i ≠ (true,true), ∃ p : G.Path (r (true,true)) (r i),
      ∀ x ∈ vertices p.1, c x = c (r (true,true)) ∨ c x = c (r i)) :
    ∃ M : MinorModel (⊤ : SimpleGraph FourRoots) G, ∀ i, r i ∈ M.bag i := by
  classical
  let s : FourRoots := (true,true)
  let I := {i : FourRoots // i ≠ s}
  have hex (i : I) := hpath i.1 i.2
  choose p hp using hex
  have hn (i : I) : ¬ (p i).1.Nil := fun h => i.2 (hr (congrArg c h.eq)).symm
  let B (i : I) := vertices (p i).1.dropLast
  let D := ⋃ i : I, B i
  have hb (i : I) : r s ∈ B i := (p i).1.dropLast.start_mem_support
  have hd : r s ∈ D := Set.mem_iUnion.mpr ⟨⟨(false,false),by decide⟩,hb _⟩
  have hconn : (G.induce D).Connected := by
    let root : D := ⟨r s,hd⟩
    let _ : Nonempty D := ⟨root⟩
    have reach (x : D) : (G.induce D).Reachable root x := by
      obtain ⟨i,hx⟩ := Set.mem_iUnion.mp x.2
      let inc := G.induceHomOfLE (Set.subset_iUnion B i)
      exact (((p i).1.dropLast.connected_induce_support.preconnected ⟨r s,hb i⟩ ⟨x.1,hx⟩).map inc.toHom)
    exact ⟨fun x y => (reach x).symm.trans (reach y)⟩
  have hno (j : FourRoots) (hj : j ≠ s) : r j ∉ D := by
    intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rcases hp i _ (before_endpoint (hn i) hi) with h | h
    · exact hj (hr h)
    · have he : j = i.1 := hr h
      have hh := (p i).2.support_nodup
      rw [← (p i).1.support_dropLast_concat (hn i), List.nodup_append'] at hh
      exact hh.2.2 (he ▸ hi) (by simp)
  let bag (i : FourRoots) : Set V := if i = s then D else {r i}
  have hroot (i : FourRoots) : r i ∈ bag i := by
    by_cases hi : i = s
    · subst i
      simpa only [bag,ite_eq_left rfl] using hd
    · simp [bag,hi]
  have hdis (i j : FourRoots) (hn : i ≠ j) : Disjoint (bag i) (bag j) := by
    by_cases hi : i = s <;> by_cases hj : j = s
    · exact (hn (hi.trans hj.symm)).elim
    · simp only [bag,ite_eq_left hi,ite_eq_right hj,Set.disjoint_singleton_right]
      exact hno j hj
    · simp only [bag,ite_eq_right hi,ite_eq_left hj,Set.disjoint_singleton_left]
      exact hno i hi
    · simp only [bag,ite_eq_right hi,ite_eq_right hj,Set.disjoint_singleton]
      exact fun h => hn (hr (congrArg c h))
  have hconnect (i : FourRoots) : (G.induce (bag i)).Connected := by
    by_cases hi : i = s
    · change (G.induce (if i = s then D else {r i})).Connected
      rw [ite_eq_left hi]
      exact hconn
    · change (G.induce (if i = s then D else {r i})).Connected
      rw [ite_eq_right hi]
      simp
  have hfromD (i : FourRoots) (hi : i ≠ s) : HasContact G D {r i} := by
    let q := (p ⟨i,hi⟩).1
    exact ⟨q.penultimate,Set.mem_iUnion.mpr ⟨⟨i,hi⟩,q.dropLast.end_mem_support⟩,
      r i,rfl,q.adj_penultimate (hn ⟨i,hi⟩)⟩
  refine ⟨⟨bag,hconnect,hdis,?_⟩,hroot⟩
  intro i j he
  have hn : i ≠ j := he
  change HasContact G (bag i) (bag j)
  by_cases hi : i = s <;> by_cases hj : j = s
  · exact (hn (hi.trans hj.symm)).elim
  · simpa only [bag,ite_eq_left hi,ite_eq_right hj] using hfromD j hj
  · simpa only [bag,ite_eq_right hi,ite_eq_left hj] using (hfromD i hi).symm
  · exact ⟨r i,hroot i,r j,hroot j,htri i j hi hj hn⟩

variable [Finite V]

/-- Choose bags for four singly represented boundary colours. If the four
roots have no independent triple, every two-colour contact is retained. -/
theorem four_singleton_bags (c : G.Coloring (Fin k)) {S : Set V} (r : FourRoots → V)
    (hr : ∀ i, r i ∈ S) (hcol : Function.Injective (c ∘ r))
    (hsingle : ∀ i, ∀ v ∈ S, c v = c (r i) → v = r i)
    (htriple : ∀ i j l : FourRoots, i ≠ j → i ≠ l → j ≠ l →
      G.Adj (r i) (r j) ∨ G.Adj (r i) (r l) ∨ G.Adj (r j) (r l)) :
    ∃ B : FourRoots → Set V, (∀ i, r i ∈ B i) ∧
      (∀ i, (G.induce (B i)).Connected) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, ∀ v ∈ B i, c v ∈ Set.range (c ∘ r)) ∧
      ∀ i j, i ≠ j → (twoColourGraph c (c (r i)) (c (r j))).Reachable (r i) (r j) →
        HasContact G (B i) (B j) := by
  classical
  obtain ⟨σ,hσ⟩ := triangle_or_matching r htriple
  let R := Set.range r
  let Q := c ⁻¹' Set.range (c ∘ r)
  let J := add_missing_contacts c R
  let H := J.induce Q
  let rt (i : FourRoots) : Q := ⟨r (σ i),⟨σ i,rfl⟩⟩
  have hrinj : Function.Injective r := fun _ _ h => hcol (congrArg c h)
  have hproper (x y : Q) (h : H.Adj x y) : c x.1 ≠ c y.1 := by
    change G.Adj x.1 y.1 ∨ (x.1 ∈ R ∧ y.1 ∈ R ∧ x.1 ≠ y.1 ∧ _) at h
    rcases h with h | ⟨⟨i,hi⟩,⟨j,hj⟩,hne,_⟩
    · exact c.valid h
    · intro he
      have h := hcol ((congrArg c hi).trans (he.trans (congrArg c hj).symm))
      exact hne (hi.symm.trans ((congrArg r h).trans hj))
  let cH : H.Coloring (Fin k) := ⟨fun x => c x.1,hproper _ _⟩
  have hcolH : Function.Injective (cH ∘ rt) := fun _ _ h => σ.injective (hcol h)
  have paths (i j : FourRoots) (hne : i ≠ j) :
      ∃ p : H.Path (rt i) (rt j), ∀ z ∈ vertices p.1, cH z = cH (rt i) ∨ cH z = cH (rt j) := by
    obtain ⟨p,hp,hpal⟩ := palette_path c (S := R) (mem_range_self (σ i)) (mem_range_self (σ j))
      (hrinj.ne (σ.injective.ne hne))
    have hm (x : V) (hx : x ∈ p.support) : x ∈ Q :=
      (hpal x hx).elim (fun he => ⟨σ i,he.symm⟩) (fun he => ⟨σ j,he.symm⟩)
    let q : H.Walk (rt i) (rt j) := p.induce Q hm
    have hmap : q.map (Embedding.induce Q).toHom = p := p.map_induce (s := Q) hm
    have hpath : q.IsPath := Walk.IsPath.of_map (hmap.symm ▸ hp)
    refine ⟨⟨q,hpath⟩,?_⟩
    intro z hz
    have hz' : z.1 ∈ (q.map (Embedding.induce Q).toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hz
    rw [hmap] at hz'
    exact hpal z.1 hz'
  have hmodel : ∃ M : MinorModel (⊤ : SimpleGraph FourRoots) H, ∀ i, rt i ∈ M.bag i := by
    rcases hσ with htri | hmatch
    · apply rooted_minor_of_triangle cH hcolH (fun i j hi hj hn => Or.inl (htri i j hi hj hn))
      exact fun i hne => paths (true,true) i hne.symm
    · have hpath (i j : Bool) := paths (false,i) (true,j)
        (fun he => Bool.false_ne_true (congrArg Prod.fst he))
      choose p hp using hpath
      let L : FourMatchingPaths H rt cH := ⟨hcolH,fun b => Or.inl (hmatch b),p,hp⟩
      exact L.rooted_minor
  obtain ⟨M,hM⟩ := hmodel
  let B (i : FourRoots) : Set V := Subtype.val '' M.bag (σ.symm i)
  have hQB (i : FourRoots) : B i ⊆ Q := by rintro _ ⟨x,hx,rfl⟩; exact x.2
  have hroot (i : FourRoots) : r i ∈ B i :=
    ⟨rt (σ.symm i),hM (σ.symm i),congrArg r (σ.apply_symm_apply i)⟩
  have hdis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp (M.disjoint (σ.symm.injective.ne hne)) hx ((Subtype.ext he : y = x) ▸ hy)
  have htrace (i : FourRoots) (x : V) (hx : x ∈ B i) (hS : x ∈ S) : x = r i := by
    obtain ⟨j,hj⟩ := hQB i hx
    have he : x = r j := hsingle j x hS hj.symm
    have hji : j = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hdis hn) (hroot j) (he ▸ hx)
    exact hji ▸ he
  have htraceR (i : FourRoots) (x : V) (hx : x ∈ B i) (hxR : x ∈ R) : x = r i := by
    obtain ⟨j,rfl⟩ := hxR
    exact htrace i (r j) hx (hr j)
  have hconn (i : FourRoots) : (G.induce (B i)).Connected := by
    let inc : H.induce (M.bag (σ.symm i)) →g G.induce (B i) := by
      let f (x : M.bag (σ.symm i)) : B i := ⟨x.1.1,⟨x.1,x.2,rfl⟩⟩
      refine ⟨f,?_⟩
      intro x y h
      change J.Adj x.1.1 y.1.1 at h
      refine h.elim id ?_
      rintro ⟨hx,hy,hne,_⟩
      exact (hne ((htraceR i _ (f x).2 hx).trans (htraceR i _ (f y).2 hy).symm)).elim
    exact (M.connected (σ.symm i)).map inc (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  refine ⟨B,hroot,hconn,hdis,fun i _ hx => hQB i hx,?_⟩
  intro i j hne hreach
  obtain ⟨x,hx,y,hy,h⟩ := M.contact (show (⊤ : SimpleGraph FourRoots).Adj (σ.symm i) (σ.symm j)
    from σ.symm.injective.ne hne)
  have hux : x.1 ∈ B i := ⟨x,hx,rfl⟩
  have huy : y.1 ∈ B j := ⟨y,hy,rfl⟩
  have hJ : J.Adj x.1 y.1 := h
  refine ⟨x.1,hux,y.1,huy,hJ.elim id ?_⟩
  rintro ⟨hxR,hyR,_,hn⟩
  exact (hn (htraceR i _ hux hxR ▸ htraceR j _ huy hyR ▸ hreach)).elim

end Paper2.ExtMader
