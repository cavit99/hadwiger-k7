import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.SidePath
import PaperFour.BagModel

namespace PaperFour.HsixOppositePairsObstruction
open C21 C21.Graph Finset
open scoped Classical
private theorem trim_pair (G : Graph) (X : Finset (Fin G.n)) {a c : Fin G.n}
    (ha : a ∈ X) (hac : a ≠ c)
    (path : Within G.graph (fun v => v ∈ X) a c) :
    ∃ R : Finset (Fin G.n), R ⊆ X ∧ c ∉ R ∧ a ∈ R ∧
      (∀ u ∈ R, ∀ v ∈ R, Within G.graph (fun z => z ∈ R) u v) ∧
      ∃ u ∈ R, G.graph.Adj u c := by
  classical
  let P : Fin G.n → Prop := fun v => v ∈ X ∧ v ≠ c
  let R := X.filter (fun v => Within G.graph P a v)
  have memR (v : Fin G.n) : v ∈ R ↔ Within G.graph P a v := by
    change v ∈ X.filter (fun w => Within G.graph P a w) ↔ _
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.finish.1, h⟩⟩
  have lift {v : Fin G.n} (h : Within G.graph P a v) :
      Within G.graph (fun z => z ∈ R) a v := by
    induction h with
    | refl hv => exact .refl ((memR _).2 (.refl hv))
    | step q adj hz ih => exact .step ih adj ((memR _).2 (.step q adj hz))
  let Contact : Prop := ∃ u, Within G.graph P a u ∧ G.graph.Adj u c
  have advance {u v : Fin G.n} (h : Within G.graph P a u ∨ Contact)
      (huv : G.graph.Adj u v) (hv : v ∈ X) : Within G.graph P a v ∨ Contact := by
    rcases h with h | h
    · by_cases he : v = c
      · exact Or.inr ⟨u, h, he ▸ huv⟩
      · exact Or.inl (.step h huv ⟨hv, he⟩)
    · exact Or.inr h
  have traverse {v : Fin G.n} (h : Within G.graph (fun z => z ∈ X) a v) :
      Within G.graph P a v ∨ Contact := by
    induction h with
    | refl hv => exact Or.inl (.refl ⟨hv, hac⟩)
    | step q adj hz ih => exact advance ih adj hz
  refine ⟨R, ?_, ?_, (memR a).2 (.refl ⟨ha, hac⟩), ?_, ?_⟩
  · intro v hv
    exact ((memR v).1 hv).finish.1
  · intro hc
    exact ((memR c).1 hc).finish.2 rfl
  · intro u hu v hv
    exact (lift ((memR u).1 hu)).reverse.trans (lift ((memR v).1 hv))
  · rcases traverse path with h | ⟨u, hu, huc⟩
    · exact (h.finish.2 rfl).elim
    · exact ⟨u, (memR u).2 hu, huc⟩

theorem hsix_opposite_pairs_obstruction : ∀ (G : Graph) (T A B : Finset (Fin G.n)) (p q : Fin G.n) (s : Fin 5 → Fin G.n), SevenColour.CriticalAt 6 G → T.card = 7 → PaperFour.Cut G T → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → B.Nonempty → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → G.boundary B = T → Function.Injective s → p ≠ q → (∀ i, s i ≠ p ∧ s i ≠ q) → T = insert p (insert q (Finset.univ.image s)) → (∀ x ∈ T, x ≠ p → G.graph.Adj p x) → (∀ x ∈ T, x ≠ q → G.graph.Adj q x) → (∀ i j, G.graph.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) → ∀ i : Fin 5, let a := s (i + 1); let b := s (i + 2); let c := s (i + 3); let d := s (i + 4); ¬ (∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ a ∈ X ∧ c ∈ X ∧ b ∈ Y ∧ d ∈ Y ∧ X ⊆ insert a (insert c A) ∧ Y ⊆ insert b (insert d A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)) := by
  classical
  intro G T A B p q s hcrit hcard hcut hsep hpart hB hBconn hboundary
    hs hpq hspq hT hpAdj hqAdj hcycle i
  let r (j : Fin 5) := s (i + j)
  let e := r 0
  let a := r 1
  let b := r 2
  let c := r 3
  let d := r 4
  change ¬ (∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ a ∈ X ∧ c ∈ X ∧
    b ∈ Y ∧ d ∈ Y ∧ X ⊆ insert a (insert c A) ∧ Y ⊆ insert b (insert d A) ∧
    (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
    (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v))
  rintro ⟨X, Y, hXY, haX, hcX, hbY, hdY, hXsub, hYsub, hXconn, hYconn⟩
  have shift : ∀ i j k : Fin 5, i + j = i + k → j = k := by decide
  have rne {j k : Fin 5} (h : j ≠ k) : r j ≠ r k :=
    fun he => h (shift i j k (hs he))
  have turn : ∀ i j : Fin 5, (i + j) + 1 = i + (j + 1) := by decide
  have rim (j : Fin 5) : G.graph.Adj (r j) (r (j + 1)) :=
    (hcycle (i + j) (i + (j + 1))).2 (Or.inl (turn i j))
  have rpq (j : Fin 5) : r j ≠ p ∧ r j ≠ q := hspq (i + j)
  have rt (j : Fin 5) : r j ∈ T := by
    rw [hT]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i + j, Finset.mem_univ _, rfl⟩))
  have pt : p ∈ T := by rw [hT]; simp
  have qt : q ∈ T := by rw [hT]; simp
  have outside {v : Fin G.n} (hv : v ∈ T) : v ∉ A ∧ v ∉ B := (hpart v).mp hv
  obtain ⟨R₀, hRsub, hcR₀, haR₀, hR₀conn, u, hu, huc⟩ :=
    trim_pair G X haX (rne (by decide : (1 : Fin 5) ≠ 3)) (hXconn a haX c hcX)
  obtain ⟨S, hSsub, hdS, hbS, hSconn, v, hv, hvd⟩ :=
    trim_pair G Y hbY (rne (by decide : (2 : Fin 5) ≠ 4)) (hYconn b hbY d hdY)
  let R := insert e R₀
  have haR : a ∈ R := Finset.mem_insert_of_mem haR₀
  have heR : e ∈ R := Finset.mem_insert_self _ _
  have reachR (x : Fin G.n) (hx : x ∈ R) : Within G.graph (fun z => z ∈ R) a x := by
    rcases Finset.mem_insert.mp hx with he | hx₀
    · rw [he]
      exact .step (.refl haR) (rim 0).symm heR
    · exact (hR₀conn a haR₀ x hx₀).mono (fun _ hz => Finset.mem_insert_of_mem hz)
  have hRconn (x : Fin G.n) (hx : x ∈ R) (y : Fin G.n) (hy : y ∈ R) :
      Within G.graph (fun z => z ∈ R) x y :=
    (reachR x hx).reverse.trans (reachR y hy)
  have avoid {Z : Finset (Fin G.n)} {x y t : Fin G.n}
      (hZ : Z ⊆ insert x (insert y A)) (ht : t ∉ A) (htx : t ≠ x) (hty : t ≠ y) :
      t ∉ Z := by
    intro hz
    simpa [htx, hty, ht] using hZ hz
  have notR {t : Fin G.n} (hte : t ≠ e) (ht : t ∉ R₀) : t ∉ R :=
    fun h => (Finset.mem_insert.mp h).elim hte ht
  have heY : e ∉ Y :=
    avoid hYsub (outside (rt 0)).1 (rne (by decide : (0 : Fin 5) ≠ 2))
      (rne (by decide : (0 : Fin 5) ≠ 4))
  have hRS : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro z hzR hzS
    rcases Finset.mem_insert.mp hzR with hz | hz
    · exact heY (hz ▸ hSsub hzS)
    · exact Finset.disjoint_left.mp hXY (hRsub hz) (hSsub hzS)
  have hcR : c ∉ R := notR (rne (by decide : (3 : Fin 5) ≠ 0)) hcR₀
  have hdR : d ∉ R := notR (rne (by decide : (4 : Fin 5) ≠ 0))
    (fun h => Finset.disjoint_left.mp hXY (hRsub h) hdY)
  have hcS : c ∉ S := fun h => Finset.disjoint_left.mp hXY hcX (hSsub h)
  have hpR : p ∉ R := notR (rpq 0).1.symm
    (fun h => avoid hXsub (outside pt).1 (rpq 1).1.symm (rpq 3).1.symm (hRsub h))
  have hqR : q ∉ R := notR (rpq 0).2.symm
    (fun h => avoid hXsub (outside qt).1 (rpq 1).2.symm (rpq 3).2.symm (hRsub h))
  have hpS : p ∉ S :=
    fun h => avoid hYsub (outside pt).1 (rpq 2).1.symm (rpq 4).1.symm (hSsub h)
  have hqS : q ∉ S :=
    fun h => avoid hYsub (outside qt).1 (rpq 2).2.symm (rpq 4).2.symm (hSsub h)
  have side {Z : Finset (Fin G.n)} {x y : Fin G.n} (hx : x ∈ T) (hy : y ∈ T)
      (hZ : Z ⊆ insert x (insert y A)) : Disjoint Z B := by
    apply Finset.disjoint_left.mpr
    intro z hz hzB
    rcases Finset.mem_insert.mp (hZ hz) with he | h
    · exact (outside hx).2 (he ▸ hzB)
    · rcases Finset.mem_insert.mp h with he | hzA
      · exact (outside hy).2 (he ▸ hzB)
      · exact Finset.disjoint_left.mp hsep.1 hzA hzB
  have hXB : Disjoint X B := side (rt 1) (rt 3) hXsub
  have hYB : Disjoint Y B := side (rt 2) (rt 4) hYsub
  have hRB : Disjoint R B := by
    apply Finset.disjoint_left.mpr
    intro z hz hzB
    rcases Finset.mem_insert.mp hz with he | hz₀
    · rw [he] at hzB
      exact (outside (rt 0)).2 hzB
    · exact Finset.disjoint_left.mp hXB (hRsub hz₀) hzB
  have hSB : Disjoint S B := by
    apply Finset.disjoint_left.mpr
    intro z hz hzB
    exact Finset.disjoint_left.mp hYB (hSsub hz) hzB
  have seesB (t : Fin G.n) (ht : t ∈ T) : ∃ z ∈ B, G.graph.Adj t z := by
    rw [← hboundary] at ht
    have h : (∃ z ∈ B, G.graph.Adj z t) ∨ (∃ z ∈ B, G.graph.Adj t z) := by
      first
      | exact Or.inl ((mem_vertexBoundary G.graph B t).mp ht).2
      | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph, Finset.Nonempty] at ht ⊢
        first
        | exact Or.inl ht.1
        | exact Or.inl ht.2
        | exact Or.inr ht.1
        | exact Or.inr ht.2
        | aesop
    rcases h with ⟨z, hz, hadj⟩ | h
    · exact ⟨z, hz, hadj.symm⟩
    · exact h
  let Good (U V : Finset (Fin G.n)) :=
    Disjoint U V ∧ ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y
  have flip {U V : Finset (Fin G.n)} (h : Good U V) : Good V U := by
    obtain ⟨hd, x, hx, y, hy, he⟩ := h
    exact ⟨hd.symm, y, hy, x, hx, he.symm⟩
  have one {U : Finset (Fin G.n)} {x y : Fin G.n}
      (hx : x ∈ U) (hy : y ∉ U) (hadj : G.graph.Adj x y) : Good U {y} := by
    refine ⟨Finset.disjoint_left.mpr ?_, x, hx, y, Finset.mem_singleton_self _, hadj⟩
    intro z hz hzy
    exact hy (Finset.mem_singleton.mp hzy ▸ hz)
  have two {x y : Fin G.n} (hne : x ≠ y) (hadj : G.graph.Adj x y) :
      Good {x} {y} :=
    one (Finset.mem_singleton_self x) (by simpa using hne.symm) hadj
  have toB {U : Finset (Fin G.n)} {x : Fin G.n}
      (hx : x ∈ U) (ht : x ∈ T) (hd : Disjoint U B) : Good U B := by
    obtain ⟨y, hy, hadj⟩ := seesB x ht
    exact ⟨hd, x, hx, y, hy, hadj⟩
  have singleB {x : Fin G.n} (hx : x ∈ T) : Good {x} B := by
    refine toB (Finset.mem_singleton_self x) hx (Finset.disjoint_left.mpr ?_)
    intro z hz hzB
    exact (outside hx).2 (Finset.mem_singleton.mp hz ▸ hzB)
  let bags (j : Fin 7) : Finset (Fin G.n) :=
    match j.val with
    | 0 => R
    | 1 => S
    | 2 => {c}
    | 3 => {d}
    | 4 => {p}
    | 5 => {q}
    | _ => B
  have upper (j k : Fin 7) (hjk : j < k) : Good (bags j) (bags k) := by
    fin_cases j <;> fin_cases k <;> try (exfalso; revert hjk; decide)
    · exact ⟨hRS, a, haR, b, hbS, rim 1⟩
    · exact one (Finset.mem_insert_of_mem hu) hcR huc
    · exact one heR hdR (rim 4).symm
    · exact one haR hpR (hpAdj a (rt 1) (rpq 1).1).symm
    · exact one haR hqR (hqAdj a (rt 1) (rpq 1).2).symm
    · exact toB haR (rt 1) hRB
    · exact one hbS hcS (rim 2)
    · exact one hv hdS hvd
    · exact one hbS hpS (hpAdj b (rt 2) (rpq 2).1).symm
    · exact one hbS hqS (hqAdj b (rt 2) (rpq 2).2).symm
    · exact toB hbS (rt 2) hSB
    · exact two (rne (by decide : (3 : Fin 5) ≠ 4)) (rim 3)
    · exact two (rpq 3).1 (hpAdj c (rt 3) (rpq 3).1).symm
    · exact two (rpq 3).2 (hqAdj c (rt 3) (rpq 3).2).symm
    · exact singleB (rt 3)
    · exact two (rpq 4).1 (hpAdj d (rt 4) (rpq 4).1).symm
    · exact two (rpq 4).2 (hqAdj d (rt 4) (rpq 4).2).symm
    · exact singleB (rt 4)
    · exact two hpq (hpAdj q qt hpq.symm)
    · exact singleB pt
    · exact singleB qt
  have pairs (j k : Fin 7) (hne : j ≠ k) : Good (bags j) (bags k) :=
    (lt_or_gt_of_ne hne).elim (upper j k) (fun h => flip (upper k j h))
  have singleConn (x : Fin G.n) :
      ∀ y ∈ ({x} : Finset (Fin G.n)), ∀ z ∈ ({x} : Finset (Fin G.n)),
        Within G.graph (fun w => w ∈ ({x} : Finset (Fin G.n))) y z := by
    intro y hy z hz
    rw [(Finset.mem_singleton.mp hy).trans (Finset.mem_singleton.mp hz).symm]
    exact .refl hz
  apply CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T hcrit hcard hcut
  refine BagModel.bag_model G bags ?_ ?_ (fun j k h => (pairs j k h).1)
    (fun j k h => (pairs j k h).2)
  · intro j
    fin_cases j
    · exact ⟨a, haR⟩
    · exact ⟨b, hbS⟩
    · exact ⟨c, Finset.mem_singleton_self _⟩
    · exact ⟨d, Finset.mem_singleton_self _⟩
    · exact ⟨p, Finset.mem_singleton_self _⟩
    · exact ⟨q, Finset.mem_singleton_self _⟩
    · exact hB
  · intro j
    fin_cases j
    · exact hRconn
    · exact hSconn
    · exact singleConn c
    · exact singleConn d
    · exact singleConn p
    · exact singleConn q
    · exact hBconn

end PaperFour.HsixOppositePairsObstruction

#print axioms PaperFour.HsixOppositePairsObstruction.hsix_opposite_pairs_obstruction
