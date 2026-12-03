module

public import Paper2.ExtMader.RootedKempe
public import Paper2.ExtMader.MatchingRecolour

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

def add_missing_contacts (c : G.Coloring (Fin k)) (S : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ∈ S ∧ y ∈ S ∧ x ≠ y ∧
    ¬ (twoColourGraph c (c x) (c y)).Reachable x y)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
    (fun ⟨hx,hy,hn,hr⟩ => Or.inr ⟨hy,hx,hn.symm,fun h => hr ((twoColourReachable_comm c _ _).2 h)⟩)⟩
  loopless := ⟨fun _ h => h.elim G.irrefl (fun hd => hd.2.2.1 rfl)⟩

theorem palette_path (c : G.Coloring (Fin k)) {S : Set V}
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ∃ p : (add_missing_contacts c S).Walk x y, p.IsPath ∧
      ∀ v ∈ vertices p, c v ∈ ({c x,c y} : Set (Fin k)) := by
  classical
  by_cases he : (twoColourGraph c (c x) (c y)).Reachable x y
  · obtain ⟨p⟩ := he
    let inc : twoColourGraph c (c x) (c y) →g add_missing_contacts c S :=
      ⟨id,fun h => Or.inl h.1⟩
    let q := p.toPath.val.map inc
    refine ⟨q,p.toPath.property.map ?_,?_⟩
    · exact fun _ _ h => h
    · intro z hz
      change z ∈ q.support at hz
      rw [Walk.support_map] at hz
      obtain ⟨w,hw,he⟩ := List.mem_map.mp hz
      change w = z at he
      subst z
      exact in_palette_of_reachable c (Or.inl rfl) ⟨p.toPath.val.takeUntil w hw⟩
  · have e : (add_missing_contacts c S).Adj x y := Or.inr ⟨hx,hy,hne,he⟩
    refine ⟨e.toWalk, ?_, ?_⟩
    · simp [Adj.toWalk,hne]
    · intro z hz
      change z ∈ [x,y] at hz
      rw [List.mem_cons, List.mem_singleton] at hz
      exact hz.elim (fun h => Or.inl (congrArg c h)) (fun h => Or.inr (congrArg c h))

/-- For three singly represented boundary colours, one may choose disjoint
connected rooted sets that retain every contact given by a two-colour
walk. All vertices used have one of the three singleton colours. -/
theorem three_singleton_bags (c : G.Coloring (Fin k)) {S : Set V} (r : Fin 3 → V)
    (hr : ∀ i, r i ∈ S) (hcol : Function.Injective (c ∘ r))
    (hsingle : ∀ i, ∀ v ∈ S, c v = c (r i) → v = r i) :
    ∃ B : Fin 3 → Set V, (∀ i, r i ∈ B i) ∧
      (∀ i, (G.induce (B i)).Connected) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, ∀ x ∈ B i, c x ∈ Set.range (c ∘ r)) ∧
      (∀ i, ∀ x ∈ B i, x ∈ S → x = r i) ∧
      ∀ i j, i ≠ j → (twoColourGraph c (c (r i)) (c (r j))).Reachable (r i) (r j) →
        HasContact G (B i) (B j) := by
  classical
  let R := Set.range r
  let J := add_missing_contacts c R
  have hrinj : Function.Injective r := fun _ _ h => hcol (congrArg c h)
  have hne (i j : Fin 3) (hn : i ≠ j) : c (r i) ≠ c (r j) := hcol.ne hn
  obtain ⟨p,hp,hpc⟩ := palette_path c (S := R) (mem_range_self 0) (mem_range_self 1) (hrinj.ne (by decide))
  obtain ⟨q,hq,hqc⟩ := palette_path c (S := R) (mem_range_self 2) (mem_range_self 0) (hrinj.ne (by decide))
  obtain ⟨t,ht,htc⟩ := palette_path c (S := R) (mem_range_self 2) (mem_range_self 1) (hrinj.ne (by decide))
  have hp2 : r 2 ∉ vertices p := fun h => (hpc _ h).elim (hne 2 0 (by decide)) (hne 2 1 (by decide))
  have hdis (v : V) (hv : v ∈ vertices p) (hq : v ∈ vertices q) (ht : v ∈ vertices t) : False := by
    rcases hpc v hv with hp | hp
    · exact (htc v ht).elim (fun h => hne 0 2 (by decide) (hp.symm.trans h))
        (fun h => hne 0 1 (by decide) (hp.symm.trans h))
    · exact (hqc v hq).elim (fun h => hne 1 2 (by decide) (hp.symm.trans h))
        (fun h => hne 1 0 (by decide) (hp.symm.trans h))
  obtain ⟨A,B,C,ha,hb,hc,hAp,hBp,hCt,hAB,hAC,hBC,hA,hB,hC,hab,hac,hbc⟩ :=
    rooted_triangle_of_three_paths p q t hp hq ht hp2 hdis
  let bag : Fin 3 → Set V := ![A,B,C]
  have hroot (i : Fin 3) : r i ∈ bag i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hcon (i : Fin 3) : (J.induce (bag i)).Connected := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
  have hd : Pairwise (fun i j => Disjoint (bag i) (bag j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact hAB | exact hAC | exact hBC |
      exact hAB.symm | exact hAC.symm | exact hBC.symm
  have hpal (i : Fin 3) (x : V) (hx : x ∈ bag i) : c x ∈ range (c ∘ r) := by
    have pcol (x : V) (h : x ∈ vertices p) : c x ∈ range (c ∘ r) :=
      (hpc x h).elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)
    fin_cases i
    · exact pcol x (hAp hx)
    · exact pcol x (hBp hx)
    · rcases hCt hx with h | h
      · exact (hqc x h).elim (fun h => ⟨2,h.symm⟩) (fun h => ⟨0,h.symm⟩)
      · exact (htc x h).elim (fun h => ⟨2,h.symm⟩) (fun h => ⟨1,h.symm⟩)
  have htrace (i : Fin 3) (x : V) (hx : x ∈ bag i) (hxS : x ∈ S) : x = r i := by
    obtain ⟨j,hj⟩ := hpal i x hx
    have hxr := hsingle j x hxS hj.symm
    have he : i = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hd hn) hx (hxr.symm ▸ hroot j)
    exact he.symm ▸ hxr
  have htraceR (i : Fin 3) (x : V) (hx : x ∈ bag i) (hxR : x ∈ R) : x = r i := by
    obtain ⟨j,rfl⟩ := hxR
    exact htrace i (r j) hx (hr j)
  have hconn (i : Fin 3) : (G.induce (bag i)).Connected := by
    let inc : J.induce (bag i) →g G.induce (bag i) := ⟨id, fun {x y} h => h.elim id
      (fun hd => (hd.2.2.1 ((htraceR i x x.2 hd.1).trans (htraceR i y y.2 hd.2.1).symm)).elim)⟩
    exact (hcon i).map inc (fun x => ⟨x,rfl⟩)
  refine ⟨bag,hroot,hconn,hd,hpal,htrace,?_⟩
  intro i j hij hreach
  have hcont : HasContact J (bag i) (bag j) := by
    fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | exact hab | exact hac | exact hbc |
      exact HasContact.symm hab | exact HasContact.symm hac | exact HasContact.symm hbc
  obtain ⟨x,hx,y,hy,h⟩ := hcont
  refine ⟨x,hx,y,hy,h.elim id ?_⟩
  rintro ⟨hxR,hyR,_,hn⟩
  exact (hn (htraceR i x hx hxR ▸ htraceR j y hy hyR ▸ hreach)).elim

private theorem two_root_sets (c : G.Coloring (Fin k)) {a b : V} (hne : a ≠ b) :
    ∃ A B : Set V, a ∈ A ∧ b ∈ B ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧ Disjoint A B ∧
      (∀ x ∈ A ∪ B, c x ∈ ({c a,c b} : Set (Fin k))) ∧
      ((twoColourGraph c (c a) (c b)).Reachable a b → HasContact G A B) := by
  classical
  let H := twoColourGraph c (c a) (c b)
  have hconn : (G.induce ({b} : Set V)).Connected := by simp
  by_cases h : H.Reachable a b
  · obtain ⟨p⟩ := h
    let inc : H →g G := ⟨id,fun h => h.1⟩
    let P := p.toPath.1.map inc
    have hpath : P.IsPath := p.toPath.2.map Function.injective_id
    have hnil : ¬ P.Nil := fun h => hne h.eq
    let A := vertices P.dropLast
    have he : b ∉ A := by
      have h := hpath.support_nodup
      rw [← P.support_dropLast_concat hnil,List.nodup_append'] at h
      exact fun hm => h.2.2 hm (List.mem_singleton.mpr rfl)
    refine ⟨A,{b},P.dropLast.start_mem_support,rfl,P.dropLast.connected_induce_support,hconn,
      Set.disjoint_singleton_right.mpr he,?_,?_⟩
    · intro x hx
      rcases hx with hx | hx
      · have hm := before_endpoint hnil hx
        change x ∈ P.support at hm
        rw [Walk.support_map] at hm
        obtain ⟨y,hy,hxy⟩ := List.mem_map.mp hm
        change y = x at hxy
        subst x
        exact in_palette_of_reachable c (Or.inl rfl) ⟨p.toPath.1.takeUntil y hy⟩
      · exact Or.inr (congrArg c hx)
    · exact fun _ => ⟨P.penultimate,P.dropLast.end_mem_support,b,rfl,P.adj_penultimate hnil⟩
  · refine ⟨{a},{b},rfl,rfl,by simp,hconn,Set.disjoint_singleton.mpr hne,?_,fun he => (h he).elim⟩
    intro x hx
    exact hx.elim (fun h => Or.inl (congrArg c h)) (fun h => Or.inr (congrArg c h))

/-- Choose connected bags for two roots and preserve their two-colour contact. -/
theorem two_singleton_bags (c : G.Coloring (Fin k)) (r : Fin 2 → V)
    (hr : Function.Injective (c ∘ r)) :
    ∃ B : Fin 2 → Set V, (∀ i, r i ∈ B i) ∧
      (∀ i, (G.induce (B i)).Connected) ∧ Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ i, ∀ v ∈ B i, c v ∈ Set.range (c ∘ r)) ∧
      ∀ i j, i ≠ j → (twoColourGraph c (c (r i)) (c (r j))).Reachable (r i) (r j) →
        HasContact G (B i) (B j) := by
  have hn : r 0 ≠ r 1 := fun he => (show (0 : Fin 2) ≠ 1 by decide) (hr (congrArg c he))
  obtain ⟨A,B,ha,hb,hA,hB,hd,hpal,hcontact⟩ := two_root_sets c hn
  let D : Fin 2 → Set V := ![A,B]
  refine ⟨D,?_,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
  · intro i
    fin_cases i
    · exact hA
    · exact hB
  · intro i j he
    fin_cases i <;> fin_cases j
    · exact (he rfl).elim
    · exact hd
    · exact hd.symm
    · exact (he rfl).elim
  · intro i x hx
    have hm : x ∈ A ∪ B := by
      fin_cases i
      · exact Or.inl hx
      · exact Or.inr hx
    exact (hpal _ hm).elim (fun h => ⟨0,h.symm⟩) (fun h => ⟨1,h.symm⟩)
  · intro i j he h
    fin_cases i <;> fin_cases j
    · exact (he rfl).elim
    · exact hcontact h
    · exact (hcontact ((twoColourReachable_comm c _ _).2 h)).symm
    · exact (he rfl).elim

end Paper2.ExtMader
