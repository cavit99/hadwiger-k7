import PaperFour.Glue

namespace PaperFour.IntersectingFourTripleTypeClose
open C21 C21.Graph Finset
open scoped Classical
private theorem close_card_two {V : Type*} [DecidableEq V] {x y : V}
    (h : x ≠ y) : ({x,y} : Finset V).card = 2 := by
  have hx : x ∉ ({y} : Finset V) := by simpa using h
  rw [Finset.card_insert_of_notMem hx] <;> simp

private theorem close_card_three {V : Type*} [DecidableEq V] {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x,y,z} : Finset V).card = 3 := by
  have hx : x ∉ ({y,z} : Finset V) := by simp [hxy, hxz]
  have hy : y ∉ ({z} : Finset V) := by simpa using hyz
  rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy] <;> simp

theorem intersecting_four_triple_type_close : ∀ (G : Graph) (T : Finset (Fin G.n)) (E : Fin 2 → Finset (Fin G.n)) (r a b : Fin G.n) (u v : Fin 2 → Fin G.n), let U := fun i j : Fin 2 => ({r,u i,v j} : Finset (Fin G.n)); let stable := fun X : Finset (Fin G.n) => G.graph.IsIndepSet (↑X : Set (Fin G.n)); let own := fun (s : Fin 2) (X Y : Finset (Fin G.n)) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ E s ∪ T, ∀ y ∈ E s ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)); let sa := fun (s i j : Fin 2) => own s (U i j) {a,v (j+1)}; let sb := fun (s i j : Fin 2) => own s (U i j) {b,u (i+1)}; SevenColour.CriticalAt 6 G → G.Separated (E 0) (E 1) → (∀ x, x ∈ T ↔ x ∉ E 0 ∧ x ∉ E 1) → [r,u 0,u 1,v 0,v 1,a,b].Nodup → T = {r,u 0,u 1,v 0,v 1,a,b} → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (G.graph.Adj x y ↔ (x ∈ ({r,a,b} : Finset (Fin G.n)) ∧ y ∈ ({r,a,b} : Finset (Fin G.n))) ∨ (x ∈ ({a,u 0,u 1} : Finset (Fin G.n)) ∧ y ∈ ({a,u 0,u 1} : Finset (Fin G.n))) ∨ (x ∈ ({b,v 0,v 1} : Finset (Fin G.n)) ∧ y ∈ ({b,v 0,v 1} : Finset (Fin G.n))))) → (∀ i j, (own 0 (U i j) {u (i+1),v (j+1)} ↔ i = j) ∧ (own 1 (U i j) {u (i+1),v (j+1)} ↔ i ≠ j)) → (∀ s i j, (i = j ↔ s = 1) → sa s i j ∨ sb s i j) → (∀ (s : Fin 2) (D : Finset (Fin G.n)), D ⊆ T → D.card = 3 → (∃ f : Fin G.n → Bool, ∀ x ∈ T \ D, ∀ y ∈ T \ D, G.graph.Adj x y → f x ≠ f y) → ∃ tag : Fin G.n → Bool, ∀ X Y : Finset (Fin G.n), X ⊆ T → Y ⊆ T → X.card = 3 → Y.card = 2 → Disjoint X Y → stable X → stable Y → (∃ e : Bool, (∀ x ∈ X \ D, tag x = e) ∧ (∀ y ∈ Y \ D, tag y = !e)) → own s X Y) → False := by
  intro G T E r a b u v U stable own sa sb hc hsep hTmem hn hT hadj hsym hmark hrequest
  let I (i : Fin 2) : Fin 7 := if i = 0 then 1 else 2
  let J (j : Fin 2) : Fin 7 := if j = 0 then 3 else 4
  let A : Finset (Fin 7) := {0,5,6}
  let B : Finset (Fin 7) := {5,1,2}
  let C : Finset (Fin 7) := {6,3,4}
  let edge (x y : Fin 7) :=
    (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C)
  let M (i j : Fin 2) : Finset (Fin 7) := {0,I i,J j}
  let L₀ (k : Fin 3) (i : Fin 2) : Fin 7 :=
    if k = 0 then 5 else if k = 1 then 6 else I (i+1)
  let R₀ (k : Fin 3) (i j : Fin 2) : Fin 7 :=
    if k = 1 then I (i+1) else J (j+1)
  let N (k : Fin 3) (i j : Fin 2) : Finset (Fin 7) := {L₀ k i,R₀ k i j}
  let F (d : Fin 3) : Finset (Fin 7) :=
    if d = 0 then {0,5,3} else if d = 1 then {0,6,1} else {0,1,3}
  let Q (d : Fin 3) : Finset (Fin 7) :=
    if d = 0 then {1,6} else if d = 1 then {3,5} else {5,4}
  have certM : ∀ i j : Fin 2, (M i j).card = 3 ∧
      ∀ x y : Fin 7, x ∈ M i j → y ∈ M i j → x ≠ y → ¬ edge x y := by
    dsimp only [M, I, J, edge, A, B, C]
    decide
  have certN : ∀ (i j : Fin 2) (k : Fin 3), (N k i j).card = 2 ∧
      Disjoint (M i j) (N k i j) ∧
      ∀ x y : Fin 7, x ∈ N k i j → y ∈ N k i j → x ≠ y → ¬ edge x y := by
    dsimp only [M, N, L₀, R₀, I, J, edge, A, B, C]
    decide
  have certF : ∀ d : Fin 3, (F d).card = 3 ∧
      ∀ x y : Fin 7, x ∉ F d → y ∉ F d → x ≠ y → edge x y →
        (x ∈ Q d ↔ y ∉ Q d) := by
    dsimp only [F, Q, edge, A, B, C]
    decide
  have allLabels : (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide
  classical
  have hnocol : ¬ G.graph.Colorable 6 := by
    first
    | exact hc.1
    | exact hc.2.1
    | exact hc.2
    | exact hc.not_colorable
    | (unfold SevenColour.CriticalAt at hc; aesop)
    | exact?
  have clash (X Y : Finset (Fin G.n)) (p : own 0 X Y) (q : own 1 X Y) : False := by
    obtain ⟨f, hf, hp⟩ := p
    obtain ⟨g, hg, hq⟩ := q
    have m₀ (x : Fin G.n) (hx : x ∉ E 1) : x ∈ E 0 ∪ T := by
      by_cases h : x ∈ E 0
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr ((hTmem x).mpr ⟨h,hx⟩))
    have m₁ (x : Fin G.n) (hx : x ∉ E 0) : x ∈ E 1 ∪ T := by
      by_cases h : x ∈ E 1
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr ((hTmem x).mpr ⟨hx,h⟩))
    apply hnocol
    refine PaperFour.Glue.partition_glue G 6 (E 0) (E 1) f g hsep ?_ ?_ ?_
    · exact fun x hx y hy => hf x (m₀ x hx) y (m₀ y hy)
    · exact fun x hx y hy => hg x (m₁ x hx) y (m₁ y hy)
    · intro x hx₀ hx₁ y hy₀ hy₁
      have hx := (hTmem x).mpr ⟨hx₀,hx₁⟩
      have hy := (hTmem y).mpr ⟨hy₀,hy₁⟩
      exact (hp x hx y hy).trans (hq x hx y hy).symm
  have injGet (l : List (Fin G.n)) (hl : l.Nodup) : Function.Injective l.get := by
    first
    | exact hl.get_injective
    | exact List.nodup_iff_injective_get.mp hl
    | induction l with
      | nil =>
        intro i
        exact Fin.elim0 i
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
        have hm (i : Fin xs.length) : xs.get i ∈ xs := by
          first | exact List.get_mem _ _ | exact List.get_mem _ | exact?
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro _
            rfl
          · intro h
            change x = xs.get j' at h
            exact (hx (h.symm ▸ hm j')).elim
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro h
            change xs.get i' = x at h
            exact (hx (h ▸ hm i')).elim
          · intro h
            change xs.get i' = xs.get j' at h
            exact congrArg Fin.succ (ih hxs h)
  let l := [r,u 0,u 1,v 0,v 1,a,b]
  let w : Fin 7 ↪ Fin G.n :=
    ⟨fun i => l.get ⟨i.val, by simpa [l] using i.isLt⟩, by
      intro i j h
      have hh := injGet l hn h
      exact Fin.ext (congrArg Fin.val hh)⟩
  have w0 : w 0 = r := rfl
  have w1 : w 1 = u 0 := rfl
  have w2 : w 2 = u 1 := rfl
  have w3 : w 3 = v 0 := rfl
  have w4 : w 4 = v 1 := rfl
  have w5 : w 5 = a := rfl
  have w6 : w 6 = b := rfl
  have wu (i : Fin 2) : w (I i) = u i := by fin_cases i <;> rfl
  have wv (j : Fin 2) : w (J j) = v j := by fin_cases j <;> rfl
  have mm (S : Finset (Fin 7)) (i : Fin 7) : w i ∈ S.map w ↔ i ∈ S := by
    constructor
    · intro h
      obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp h
      exact w.injective hji ▸ hj
    · intro h
      exact Finset.mem_map.mpr ⟨i,h,rfl⟩
  have tmap : (Finset.univ : Finset (Fin 7)).map w = T := by
    rw [allLabels, hT]
    simp only [Finset.map_insert, Finset.map_singleton, w0, w1, w2, w3, w4, w5, w6]
  have amap : A.map w = {r,a,b} := by
    simp only [A, Finset.map_insert, Finset.map_singleton, w0, w5, w6]
  have bmap : B.map w = {a,u 0,u 1} := by
    simp only [B, Finset.map_insert, Finset.map_singleton, w5, w1, w2]
  have cmap : C.map w = {b,v 0,v 1} := by
    simp only [C, Finset.map_insert, Finset.map_singleton, w6, w3, w4]
  have msub (S : Finset (Fin 7)) : S.map w ⊆ T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    rw [← tmap]
    exact (mm _ i).mpr (Finset.mem_univ i)
  have pull (i j : Fin 7) (he : G.graph.Adj (w i) (w j)) : edge i j := by
    have hi := msub _ ((mm _ i).mpr (Finset.mem_univ i))
    have hj := msub _ ((mm _ j).mpr (Finset.mem_univ j))
    have ht := (hadj (w i) hi (w j) hj he.ne).mp he
    simpa only [edge, ← amap, ← bmap, ← cmap, mm] using ht
  have stableMap (S : Finset (Fin 7))
      (hS : ∀ x y : Fin 7, x ∈ S → y ∈ S → x ≠ y → ¬ edge x y) :
      stable (S.map w) := by
    intro x hx y hy hxy he
    change x ∈ S.map w at hx
    change y ∈ S.map w at hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    exact hS i j hi hj (fun h => hxy (congrArg (fun k => w k) h)) (pull i j he)
  let L (k : Fin 3) (i : Fin 2) := if k = 0 then a else if k = 1 then b else u (i+1)
  let R (k : Fin 3) (i j : Fin 2) := if k = 1 then u (i+1) else v (j+1)
  let Y (k : Fin 3) (i j : Fin 2) : Finset (Fin G.n) := {L k i,R k i j}
  let D (d : Fin 3) : Finset (Fin G.n) :=
    if d = 0 then {r,a,v 0} else if d = 1 then {r,b,u 0} else {r,u 0,v 0}
  have umap (i j : Fin 2) : (M i j).map w = U i j := by
    simp only [M, U, Finset.map_insert, Finset.map_singleton, w0, wu, wv]
  have lmap (k : Fin 3) (i : Fin 2) : w (L₀ k i) = L k i := by
    by_cases h₀ : k = 0
    · simp [L₀, L, h₀, w5]
    · by_cases h₁ : k = 1 <;> simp [L₀, L, h₀, h₁, w6, wu]
  have rmap (k : Fin 3) (i j : Fin 2) : w (R₀ k i j) = R k i j := by
    by_cases h : k = 1 <;> simp [R₀, R, h, wu, wv]
  have ymap (k : Fin 3) (i j : Fin 2) : (N k i j).map w = Y k i j := by
    simp only [N, Y, Finset.map_insert, Finset.map_singleton, lmap, rmap]
  have dmap (d : Fin 3) : (F d).map w = D d := by
    by_cases h₀ : d = 0
    · simp [F, D, h₀, Finset.map_insert, Finset.map_singleton, w0, w5, w3]
    · by_cases h₁ : d = 1 <;>
        simp [F, D, h₀, h₁, Finset.map_insert, Finset.map_singleton, w0, w1, w3, w6]
  have dbip (d : Fin 3) :
      ∃ f : Fin G.n → Bool, ∀ x ∈ T \ D d, ∀ y ∈ T \ D d,
        G.graph.Adj x y → f x ≠ f y := by
    refine ⟨fun x => decide (x ∈ (Q d).map w), ?_⟩
    intro x hx y hy he
    obtain ⟨hxT,hxD⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyT,hyD⟩ := Finset.mem_sdiff.mp hy
    rw [← tmap] at hxT hyT
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hxT
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hyT
    rw [← dmap] at hxD hyD
    have hp := (certF d).2 i j
      (fun h => hxD ((mm _ i).mpr h)) (fun h => hyD ((mm _ j).mpr h))
      (fun h => he.ne (congrArg (fun k => w k) h)) (pull i j he)
    by_cases h : i ∈ Q d
    · have h' := hp.mp h
      simp [mm, h, h']
    · have h' : j ∈ Q d := by
        by_contra hn'
        exact h (hp.mpr hn')
      simp [mm, h, h']
  have tags (s : Fin 2) (d : Fin 3) :
      ∃ tag : Fin G.n → Bool, ∀ (i j : Fin 2) (k : Fin 3) (e : Bool),
        (r ∉ D d → tag r = e) →
        (u i ∉ D d → tag (u i) = e) →
        (v j ∉ D d → tag (v j) = e) →
        (L k i ∉ D d → tag (L k i) = !e) →
        (R k i j ∉ D d → tag (R k i j) = !e) →
        own s (U i j) (Y k i j) := by
    have hdsub : D d ⊆ T := by rw [← dmap]; exact msub _
    have hdcard : (D d).card = 3 := by simpa only [← dmap, Finset.card_map] using (certF d).1
    obtain ⟨tag, ht⟩ := hrequest s (D d) hdsub hdcard (dbip d)
    refine ⟨tag, fun i j k e hr hi hj hl hq => ?_⟩
    have hu : U i j ⊆ T := by rw [← umap]; exact msub _
    have hy : Y k i j ⊆ T := by rw [← ymap]; exact msub _
    have cu : (U i j).card = 3 := by simpa only [← umap, Finset.card_map] using (certM i j).1
    have cy : (Y k i j).card = 2 := by simpa only [← ymap, Finset.card_map] using (certN i j k).1
    have hsU : stable (U i j) := by rw [← umap]; exact stableMap _ (certM i j).2
    have hsY : stable (Y k i j) := by rw [← ymap]; exact stableMap _ (certN i j k).2.2
    have hdis : Disjoint (U i j) (Y k i j) := by
      rw [← umap, ← ymap]
      apply Finset.disjoint_left.mpr
      intro x hx hy'
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.disjoint_left.mp (certN i j k).2.1 hz ((mm _ z).mp hy')
    refine ht _ _ hu hy cu cy hdis hsU hsY ⟨e, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx,hxd⟩ := Finset.mem_sdiff.mp hx
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h] at hxd ⊢
        exact hr hxd
      · rw [h] at hxd ⊢
        exact hi hxd
      · rw [h] at hxd ⊢
        exact hj hxd
    · intro x hx
      obtain ⟨hx,hxd⟩ := Finset.mem_sdiff.mp hx
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h
      · rw [h] at hxd ⊢
        exact hl hxd
      · rw [h] at hxd ⊢
        exact hq hxd
  have plus₀ : (0 : Fin 2) + 1 = 1 := by decide
  have plus₁ : (1 : Fin 2) + 1 = 0 := by decide
  have k10 : (1 : Fin 3) ≠ 0 := by decide
  have k20 : (2 : Fin 3) ≠ 0 := by decide
  have k21 : (2 : Fin 3) ≠ 1 := by decide
  have flip (p q : Bool) (h : p ≠ q) : q = !p := by
    cases p <;> cases q <;> simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
  have row (s i : Fin 2) : sa s i 0 ∨ sa s i 1 := by
    obtain ⟨tag, ht⟩ := tags s 0
    by_cases h : tag (u i) = tag (v 1)
    · right
      apply ht i 1 0 (tag (u i)) <;>
        simp [D, L, R, plus₁, h, Finset.mem_insert, Finset.mem_singleton]
    · left
      have h' := flip _ _ h
      apply ht i 0 0 (tag (u i)) <;>
        simp [D, L, R, plus₀, h', Finset.mem_insert, Finset.mem_singleton]
  have col (s j : Fin 2) : sb s 0 j ∨ sb s 1 j := by
    obtain ⟨tag, ht⟩ := tags s 1
    by_cases h : tag (v j) = tag (u 1)
    · right
      apply ht 1 j 1 (tag (v j)) <;>
        simp [D, L, R, plus₁, k10, h, Finset.mem_insert, Finset.mem_singleton]
    · left
      have h' := flip _ _ h
      apply ht 0 j 1 (tag (v j)) <;>
        simp [D, L, R, plus₀, k10, h', Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨tag, ht⟩ := tags 0 2
  have heq : tag (v 1) = tag (u 1) := by
    by_contra h
    have h' := flip _ _ h
    have hs : own 0 (U 0 1) {u (0+1),v (1+1)} := by
      apply ht 0 1 2 (tag (v 1)) <;>
        simp [D, L, R, plus₀, plus₁, k20, k21, h',
          Finset.mem_insert, Finset.mem_singleton]
    exact (by decide : (0 : Fin 2) ≠ 1) ((hsym 0 1).1.mp hs)
  have da : sa 0 0 0 ∨ sa 0 1 1 := by
    by_cases h : tag (v 1) = tag a
    · left
      apply ht 0 0 0 (!(tag a)) <;>
        simp [D, L, R, plus₀, k20, k21, h, Finset.mem_insert, Finset.mem_singleton]
    · right
      have h' := flip _ _ h
      apply ht 1 1 0 (tag (v 1)) <;>
        simp [D, L, R, plus₁, k20, k21, heq, h',
          Finset.mem_insert, Finset.mem_singleton]
  have db : sb 0 0 0 ∨ sb 0 1 1 := by
    by_cases h : tag (u 1) = tag b
    · left
      apply ht 0 0 1 (!(tag b)) <;>
        simp [D, L, R, plus₀, k10, k20, k21, h,
          Finset.mem_insert, Finset.mem_singleton]
    · right
      have h' := flip _ _ h
      apply ht 1 1 1 (tag (u 1)) <;>
        simp [D, L, R, plus₁, k10, k20, k21, heq, h',
          Finset.mem_insert, Finset.mem_singleton]
  have ca (i j : Fin 2) (p : sa 0 i j) (q : sa 1 i j) : False := clash _ _ p q
  have cb (i j : Fin 2) (p : sb 0 i j) (q : sb 1 i j) : False := clash _ _ p q
  have ea (i : Fin 2) (p : sa 0 i 0) (q : sa 0 i 1) : False :=
    (row 1 i).elim (ca i 0 p) (ca i 1 q)
  have eb (j : Fin 2) (p : sb 0 0 j) (q : sb 0 1 j) : False :=
    (col 1 j).elim (cb 0 j p) (cb 1 j q)
  rcases da with p | p <;> rcases db with q | q
  · exact (hmark 1 0 0 (by decide)).elim (ca 0 0 p) (cb 0 0 q)
  · exact (hmark 0 0 1 (by decide)).elim (ea 0 p) (fun h => eb 1 h q)
  · exact (hmark 0 1 0 (by decide)).elim (fun h => ea 1 h p) (eb 0 q)
  · exact (hmark 1 1 1 (by decide)).elim (ca 1 1 p) (cb 1 1 q)

end PaperFour.IntersectingFourTripleTypeClose

#print axioms PaperFour.IntersectingFourTripleTypeClose.intersecting_four_triple_type_close
