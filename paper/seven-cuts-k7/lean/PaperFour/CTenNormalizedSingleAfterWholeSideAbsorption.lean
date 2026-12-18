import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.CutColourMatching
import PaperFour.CompletionC10

namespace PaperFour.CTenNormalizedSingleAfterWholeSideAbsorption
open C21 C21.Graph Finset
open scoped Classical
private def ctenEdges : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)]

private def ctenPerm (r : Fin 3) : Equiv.Perm (Fin 7) :=
  if r = 0 then Equiv.refl _
  else if r = 1 then (Equiv.swap 0 5).trans (Equiv.swap 1 2)
  else (Equiv.swap 0 6).trans (Equiv.swap 1 3)

private theorem cten_perm_preserves :
    ∀ (r : Fin 3) (i j : Fin 7),
      ((i,j) ∈ ctenEdges ∨ (j,i) ∈ ctenEdges) ↔
        ((ctenPerm r i,ctenPerm r j) ∈ ctenEdges ∨
          (ctenPerm r j,ctenPerm r i) ∈ ctenEdges) := by
  intro r i j
  fin_cases r <;> fin_cases i <;> fin_cases j
  all_goals
    first
    | decide
    | simp [ctenPerm, ctenEdges, Equiv.trans_apply, Equiv.swap_apply_def] <;> decide
private theorem cten_normalize_edge :
    ∀ i j : Fin 7, (i,j) ∈ ctenEdges →
      ∃ (r : Fin 3) (k : Fin 7), k ∈ ({2,3,4} : Finset (Fin 7)) ∧
        ((ctenPerm r 0,ctenPerm r k) = (i,j) ∨
          (ctenPerm r k,ctenPerm r 0) = (i,j)) := by
  intro i j h
  simp only [ctenEdges, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ⟨0, 2, by simp, Or.inl (by decide)⟩
  · exact ⟨0, 3, by simp, Or.inl (by decide)⟩
  · exact ⟨0, 4, by simp, Or.inl (by decide)⟩
  · exact ⟨1, 2, by simp, Or.inr (by decide)⟩
  · exact ⟨1, 3, by simp, Or.inr (by decide)⟩
  · exact ⟨1, 4, by simp, Or.inr (by decide)⟩
  · exact ⟨2, 3, by simp, Or.inr (by decide)⟩
  · exact ⟨2, 2, by simp, Or.inr (by decide)⟩
  · exact ⟨2, 4, by simp, Or.inr (by decide)⟩
private theorem cten_absorb_side (G : Graph) (A B T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (hc : SevenColour.CriticalAt 6 G)
    (hAB : Disjoint A B) (hTB : ∀ x ∈ T, x ∉ B)
    (ht : Function.Injective t) (htT : ∀ i, t i ∈ T)
    (hB : ∀ u ∈ B, ∀ v ∈ B, Within G.graph (fun z => z ∈ B) u v)
    (hN : ∀ i, ∃ u ∈ B, G.graph.Adj u (t i)) :
    ∃ f : Fin G.n → Fin 6,
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        ∀ i, i ≠ 0 → f (t i) ≠ f (t 0) := by
  have hne {x y : Fin G.n} (h : G.graph.Adj x y) : x ≠ y := by
    first
    | exact h.ne
    | exact G.graph.ne_of_adj h
    | intro heq
      subst y
      exact G.graph.loopless x h
  let S := insert (t 0) B
  let J : SimpleGraph (Fin G.n) :=
    { Adj := fun x y => G.graph.Adj x y ∧ x ∈ S ∧ y ∈ S
      symm := by
        first
        | intro x y h
          exact ⟨h.1.symm, h.2.2, h.2.1⟩
        | constructor
          intro x y h
          exact ⟨h.1.symm, h.2.2, h.2.1⟩
      loopless := by
        first
        | intro x h
          exact hne h.1 rfl
        | constructor
          intro x h
          exact hne h.1 rfl }
  have jAdj {x y : Fin G.n} (h : J.Adj x y) :
      G.graph.Adj x y ∧ x ∈ S ∧ y ∈ S := h
  have hJG : J ≤ G.graph := fun _ _ h => (jAdj h).1
  have jEdge {x y : Fin G.n} (h : G.graph.Adj x y)
      (hx : x ∈ S) (hy : y ∈ S) : J.Reachable x y :=
    ⟨.cons ⟨h, hx, hy⟩ .nil⟩
  have jReach {x y : Fin G.n} (h : J.Reachable x y) :
      x = y ∨ x ∈ S ∧ y ∈ S := by
    rcases h with ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | cons h _ ih =>
        obtain ⟨_, hx, hy⟩ := jAdj h
        rcases ih with heq | hz
        · exact Or.inr ⟨hx, heq ▸ hy⟩
        · exact Or.inr ⟨hx, hz.2⟩
  have jWithin {x y : Fin G.n} (h : Within G.graph (fun z => z ∈ B) x y) :
      J.Reachable x y := by
    induction h with
    | refl _ => exact ⟨.nil⟩
    | step q hadj hz ih =>
        exact ih.trans (jEdge hadj (Finset.mem_insert_of_mem q.finish)
          (Finset.mem_insert_of_mem hz))
  obtain ⟨b₀, hb₀, hb₀adj⟩ := hN 0
  have hR₀ : J.Reachable b₀ (t 0) :=
    jEdge hb₀adj (Finset.mem_insert_of_mem hb₀) (Finset.mem_insert_self _ _)
  obtain ⟨f, hSame, hDiff⟩ :=
    PaperFour.Quotient.colour_components G 6 hc J hJG b₀ (t 0) hR₀ (hne hb₀adj)
  have hRetained {x : Fin G.n} (hxS : x ∈ S) (hx : x ∈ A ∪ T) : x = t 0 := by
    rcases Finset.mem_insert.mp hxS with heq | hb
    · exact heq
    · rcases Finset.mem_union.mp hx with ha | hxT
      · exact False.elim (Finset.disjoint_left.mp hAB ha hb)
      · exact False.elim (hTB x hxT hb)
  refine ⟨f, ?_, ?_⟩
  · intro u hu v hv huv
    apply hDiff u v huv
    intro hr
    rcases jReach hr with heq | ⟨huS, hvS⟩
    · exact hne huv heq
    · exact hne huv ((hRetained huS hu).trans (hRetained hvS hv).symm)
  · intro i hi
    obtain ⟨b, hb, hba⟩ := hN i
    have hbS : b ∈ S := Finset.mem_insert_of_mem hb
    have hbR : J.Reachable b (t 0) := (jWithin (hB b hb b₀ hb₀)).trans hR₀
    have hiS : t i ∉ S := by
      intro h
      rcases Finset.mem_insert.mp h with heq | hiB
      · exact hi (ht heq)
      · exact hTB (t i) (htT i) hiB
    have hbd : f b ≠ f (t i) := by
      apply hDiff b (t i) hba
      intro hr
      rcases jReach hr with heq | ⟨_, hiS'⟩
      · exact hiS (heq ▸ hbS)
      · exact hiS hiS'
    intro heq
    exact hbd ((hSame b (t 0) hbR).trans heq.symm)
theorem cten_normalized_single_after_whole_side_absorption : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z, z ∈ T ↔ ∃ i, t i = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ u ∈ B, ∀ v ∈ B, Within G.graph (fun z => z ∈ B) u v) → (∀ i, ∃ u ∈ B, G.graph.Adj u (t i)) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → ∃ (π : Equiv.Perm (Fin 7)) (k : Fin 7) (f : Fin G.n → Fin 6), k ∈ ({2,3,4} : Finset (Fin 7)) ∧ (∀ i j, ((i,j) ∈ E ∨ (j,i) ∈ E) ↔ ((π i,π j) ∈ E ∨ (π j,π i) ∈ E)) ∧ (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j, i < j → (f (t (π i)) = f (t (π j)) ↔ i = 0 ∧ j = k)) := by
  intro G A B T t hc hsep hT ht hEnum hInd hB hN E hE owns hDouble
  obtain ⟨f, hProper, hZero⟩ :=
    cten_absorb_side G A B T t hc hsep.1 (fun x hx => ((hT x).1 hx).2)
      ht (fun i => (hEnum _).2 ⟨i, rfl⟩) hB hN
  have hE' : ∀ i j, (i,j) ∈ ctenEdges ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := hE
  let F := ctenEdges.toFinset
  have hF : ∀ i j, (i,j) ∈ F ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
    intro i j
    simpa only [F, List.mem_toFinset] using hE' i j
  let m := F.filter (fun e => f (t e.1) = f (t e.2))
  obtain ⟨hmlo, _, hmDisj, hmEq⟩ :=
    PaperFour.CutColourMatching.cut_colour_matching G T t F f ht hEnum hF hInd
      (fun u hu v hv => hProper u (Finset.mem_union.mpr (Or.inr hu))
        v (Finset.mem_union.mpr (Or.inr hv)))
  change ∀ i j : Fin 7, i ≠ j →
    (f (t i) = f (t j) ↔ (i,j) ∈ m ∨ (j,i) ∈ m) at hmEq
  have hmEdge (e : Fin 7 × Fin 7) (he : e ∈ m) : e ∈ ctenEdges := by
    have h : e ∈ F := (Finset.mem_filter.mp he).1
    simpa only [F, List.mem_toFinset] using h
  have edgeLt (e : Fin 7 × Fin 7) (he : e ∈ ctenEdges) : e.1 < e.2 :=
    ((hE' e.1 e.2).1 he).1
  have hmRow (e : Fin 7 × Fin 7) (he : e ∈ m) : e.2 = 5 ∨ e.2 = 6 := by
    have hedge : (e.1,e.2) ∈ ctenEdges := hmEdge e he
    have hnz : e.1 ≠ 0 := by
      intro he₀
      have hlt := edgeLt e (hmEdge e he)
      have heq : f (t e.1) = f (t e.2) := (Finset.mem_filter.mp he).2
      rw [he₀] at hlt heq
      exact hZero e.2 (ne_of_gt hlt) heq.symm
    simp only [ctenEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hedge
    rcases hedge with h | h | h | h | h | h | h | h | h
    all_goals
      first
      | exact False.elim (hnz h.1)
      | exact Or.inl h.2
      | exact Or.inr h.2
  have apart {a b : Fin 7 × Fin 7}
      (hd : Disjoint ({a.1,a.2} : Finset (Fin 7)) {b.1,b.2}) :
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
    have noCommon (i : Fin 7) (hi : i ∈ ({a.1,a.2} : Finset (Fin 7)))
        (hj : i ∈ ({b.1,b.2} : Finset (Fin 7))) : False :=
      Finset.disjoint_left.mp hd hi hj
    exact ⟨fun h => noCommon a.1 (by simp) (by simp [h]),
      fun h => noCommon a.1 (by simp) (by simp [h]),
      fun h => noCommon a.2 (by simp) (by simp [h]),
      fun h => noCommon a.2 (by simp) (by simp [h])⟩
  have hmNoTriple (q e p : Fin 7 × Fin 7) (hq : q ∈ m) (he : e ∈ m) (hp : p ∈ m)
      (hqe : q ≠ e) (hqp : q ≠ p) (hep : e ≠ p) : False := by
    have dqe := (apart (hmDisj q hq e he hqe)).2.2.2
    have dqp := (apart (hmDisj q hq p hp hqp)).2.2.2
    have dep := (apart (hmDisj e he p hp hep)).2.2.2
    rcases hmRow q hq with hq₅ | hq₆ <;>
      rcases hmRow e he with he₅ | he₆ <;>
      rcases hmRow p hp with hp₅ | hp₆
    all_goals
      first
      | exact dqe (hq₅.trans he₅.symm)
      | exact dqe (hq₆.trans he₆.symm)
      | exact dqp (hq₅.trans hp₅.symm)
      | exact dqp (hq₆.trans hp₆.symm)
      | exact dep (he₅.trans hp₅.symm)
      | exact dep (he₆.trans hp₆.symm)
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < m.card from hmlo)
  have hqE := hmEdge q hq
  have hmOnly (e : Fin 7 × Fin 7) (he : e ∈ m) : e = q := by
    by_cases heq : e = q
    · exact heq
    exfalso
    have hqe : q ≠ e := fun h => heq h.symm
    have heE := hmEdge e he
    have hde (p : Fin 7 × Fin 7) : p ∈ m ↔ p ∈ ({q,e} : Finset (Fin 7 × Fin 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        by_cases hpq : p = q
        · exact Or.inl hpq
        by_cases hpe : p = e
        · exact Or.inr hpe
        exact False.elim (hmNoTriple q e p hq he hp hqe
          (fun h => hpq h.symm) (fun h => hpe h.symm))
      · rintro (hp | hp)
        · rw [hp]
          exact hq
        · rw [hp]
          exact he
    obtain ⟨p, hpE, hpq, hpe⟩ :=
      PaperFour.CompletionC10.completion_c10.2 q hqE e heE
        (apart (hmDisj e he q hq heq))
    have hnd : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := apart (hmDisj q hq e he hqe)
      obtain ⟨h₅,h₆,h₇,h₈⟩ := hpq
      obtain ⟨h₉,h₁₀,h₁₁,h₁₂⟩ := hpe
      simp [List.nodup_cons, ne_of_lt (edgeLt q hqE),
        ne_of_lt (edgeLt e heE), ne_of_lt (edgeLt p hpE), h₁, h₂, h₃, h₄,
        Ne.symm h₅, Ne.symm h₆, Ne.symm h₇, Ne.symm h₈,
        Ne.symm h₉, Ne.symm h₁₀, Ne.symm h₁₁, Ne.symm h₁₂]
    apply hDouble q hqE e heE p hpE hnd
    refine ⟨f, hProper, ?_⟩
    intro i j hij
    have hback : (j,i) ∉ m := by
      intro hh
      exact (not_lt_of_ge hij.le) (edgeLt (j,i) (hmEdge (j,i) hh))
    have hh := hmEq i j (ne_of_lt hij)
    constructor
    · intro h
      rcases hh.mp h with hforward | hreverse
      · exact (hde (i,j)).mp hforward
      · exact False.elim (hback hreverse)
    · intro h
      exact hh.mpr (Or.inl ((hde (i,j)).mpr h))
  have hmem (e : Fin 7 × Fin 7) : e ∈ m ↔ e = q :=
    ⟨hmOnly e, fun h => h.symm ▸ hq⟩
  obtain ⟨r, k, hk, hpair⟩ := cten_normalize_edge q.1 q.2 hqE
  let π := ctenPerm r
  change (π 0,π k) = q ∨ (π k,π 0) = q at hpair
  refine ⟨π, k, f, hk, cten_perm_preserves r, hProper, ?_⟩
  have hdecode {a b : Fin 7} (h : (π a,π b) = q) :
      (a = 0 ∧ b = k) ∨ (b = 0 ∧ a = k) := by
    rcases hpair with hp | hp
    · have h' := h.trans hp.symm
      exact Or.inl ⟨π.injective (congrArg Prod.fst h'), π.injective (congrArg Prod.snd h')⟩
    · have h' := h.trans hp.symm
      exact Or.inr ⟨π.injective (congrArg Prod.snd h'), π.injective (congrArg Prod.fst h')⟩
  intro i j hij
  have hh := hmEq (π i) (π j) (fun h => (ne_of_lt hij) (π.injective h))
  have hj₀ (h : j = 0) : False :=
    (not_lt_of_ge (Fin.zero_le i)) (h ▸ hij)
  constructor
  · intro h
    rcases hh.mp h with hijm | hjim
    · rcases hdecode ((hmem (π i,π j)).mp hijm) with heq | ⟨hj, _⟩
      · exact heq
      · exact False.elim (hj₀ hj)
    · rcases hdecode ((hmem (π j,π i)).mp hjim) with ⟨hj, _⟩ | heq
      · exact False.elim (hj₀ hj)
      · exact heq
  · rintro ⟨hi, hj⟩
    apply hh.mpr
    rcases hpair with hp | hp
    · exact Or.inl ((hmem (π i,π j)).mpr (hi.symm ▸ hj.symm ▸ hp))
    · exact Or.inr ((hmem (π j,π i)).mpr (hi.symm ▸ hj.symm ▸ hp))

end PaperFour.CTenNormalizedSingleAfterWholeSideAbsorption

#print axioms PaperFour.CTenNormalizedSingleAfterWholeSideAbsorption.cten_normalized_single_after_whole_side_absorption
