import PaperFour

namespace PaperFour.IntersectingMatchingShapes
open C21 C21.Graph Finset
open scoped Classical
private abbrev ShapeMatrix := Fin 3 → Fin 3 → Bool

private def shapeRows : List (Fin 3) := [0, 1, 2]

private def shapeVertices : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def shapePairs : List (Fin 3 × Fin 3) :=
  shapeRows.flatMap fun i => shapeRows.map fun j => (i, j)

private theorem shapePair_mem (e : Fin 3 × Fin 3) : e ∈ shapePairs := by
  obtain ⟨i, j⟩ := e
  fin_cases i <;> fin_cases j <;> decide

private theorem shapeVertex_mem (a : Fin 6) : a ∈ shapeVertices := by
  fin_cases a <;> decide

private def shapeLeft (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
private def shapeRight (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

private theorem shapeSplit (a : Fin 6) :
    (∃ i, a = shapeLeft i) ∨ (∃ i, a = shapeRight i) := by
  by_cases h : a.val < 3
  · exact Or.inl ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · refine Or.inr ⟨⟨a.val - 3, by omega⟩, Fin.ext ?_⟩
    change a.val = a.val - 3 + 3
    omega

private def shapeAdj (B : ShapeMatrix) (a b : Fin 6) : Bool :=
  if ha : a.val < 3 then
    if hb : b.val < 3 then false
    else B ⟨a.val, ha⟩ ⟨b.val - 3, by omega⟩
  else
    if hb : b.val < 3 then B ⟨b.val, hb⟩ ⟨a.val - 3, by omega⟩
    else false

private theorem shapeAdj_LL (B : ShapeMatrix) (i j : Fin 3) :
    shapeAdj B (shapeLeft i) (shapeLeft j) = false := by
  simp [shapeAdj, shapeLeft, i.isLt, j.isLt]

private theorem shapeAdj_LR (B : ShapeMatrix) (i j : Fin 3) :
    shapeAdj B (shapeLeft i) (shapeRight j) = B i j := by
  have hj : ¬ j.val + 3 < 3 := by omega
  simp [shapeAdj, shapeLeft, shapeRight, i.isLt, hj]

private theorem shapeAdj_RL (B : ShapeMatrix) (i j : Fin 3) :
    shapeAdj B (shapeRight j) (shapeLeft i) = B i j := by
  have hj : ¬ j.val + 3 < 3 := by omega
  simp [shapeAdj, shapeLeft, shapeRight, i.isLt, hj]

private theorem shapeAdj_RR (B : ShapeMatrix) (i j : Fin 3) :
    shapeAdj B (shapeRight i) (shapeRight j) = false := by
  have hi : ¬ i.val + 3 < 3 := by omega
  have hj : ¬ j.val + 3 < 3 := by omega
  simp [shapeAdj, shapeRight, hi, hj]

private def shapeBits (x y z : Fin 8) : ShapeMatrix :=
  fun i j => (if i = 0 then x else if i = 1 then y else z).val.testBit j.val

private theorem shapeRow_bits (a b c : Bool) :
    ∃ x : Fin 8, x.val.testBit 0 = a ∧ x.val.testBit 1 = b ∧ x.val.testBit 2 = c := by
  cases a <;> cases b <;> cases c
  · exact ⟨0, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨7, by decide⟩

private theorem shapeRow (f : Fin 3 → Bool) :
    ∃ x : Fin 8, ∀ j, x.val.testBit j.val = f j := by
  obtain ⟨x, h₀, h₁, h₂⟩ := shapeRow_bits (f 0) (f 1) (f 2)
  exact ⟨x, by intro j; fin_cases j <;> assumption⟩

private theorem shapeAnd {a b : Bool} :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem shapeImp {a b : Bool} :
    (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem shapeNot {a : Bool} : (!a) = true ↔ a ≠ true := by
  cases a <;> decide

private theorem shapeAny_false {α : Type} (l : List α) (p : α → Bool)
    (h : ∀ a ∈ l, p a ≠ true) : l.any p = false := by
  cases he : l.any p with
  | false => rfl
  | true =>
    obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp he
    exact (h a ha hp).elim

private def shapeThird (i k : Fin 3) : Fin 3 :=
  ⟨(6 - i.val - k.val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem shapeThird_eq (i k l : Fin 3) :
    i ≠ k → i ≠ l → k ≠ l → shapeThird i k = l := by
  fin_cases i <;> fin_cases k <;> fin_cases l <;> decide

private def shapeEdges (B : ShapeMatrix) : List (Fin 3 × Fin 3) :=
  shapePairs.filter fun e => B e.1 e.2

private def shapeNear (B : ShapeMatrix) (e : Fin 3 × Fin 3) : Bool :=
  shapePairs.any fun f => B f.1 f.2 &&
    decide ((e.1 = f.1 ∧ e.2 ≠ f.2) ∨ (e.2 = f.2 ∧ e.1 ≠ f.1))

private def shapeRect (B : ShapeMatrix) (e f : Fin 3 × Fin 3) : Bool :=
  decide (e.1 ≠ f.1 ∧ e.2 ≠ f.2) &&
    (B e.1 f.2 && (B f.1 f.2 && B f.1 e.2))

private def shapeMax (B : ShapeMatrix) (i j : Fin 3) : Bool :=
  B i j || (!(shapeRows.any fun k => B i k) || !(shapeRows.any fun k => B k j))

private def shapeMate (B : ShapeMatrix) (e f : Fin 3 × Fin 3) : Bool :=
  decide (e.1 ≠ f.1 ∧ e.2 ≠ f.2) &&
    (shapeMax B f.1 f.2 && shapeMax B (shapeThird e.1 f.1) (shapeThird e.2 f.2))

private def shapePass (B : ShapeMatrix) : Bool :=
  decide (3 ≤ (shapeEdges B).length) &&
    (shapePairs.all fun e => !B e.1 e.2 ||
      (shapeNear B e &&
        ((shapePairs.all fun f => !shapeRect B e f) && shapePairs.any (shapeMate B e))))

private def shapePatterns : List (List (Fin 6 × Fin 6)) :=
  [[(0,1),(0,2),(0,3)], [(0,1),(1,2),(2,3)],
    [(0,1),(1,2),(2,3),(3,4)], [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]]

private def shapeDegree (B : ShapeMatrix) (a : Fin 6) : ℕ :=
  (shapeVertices.filter (shapeAdj B a)).length

private def shapeCentre (B : ShapeMatrix) : Option (Fin 6) :=
  shapeVertices.find? fun a => decide (shapeDegree B a = 3)

private def shapeKind (B : ShapeMatrix) : Fin 4 :=
  match shapeCentre B with
  | some _ => 0
  | none =>
    if (shapeEdges B).length = 3 then 1
    else if (shapeEdges B).length = 4 then 2 else 3

private def shapeTarget (B : ShapeMatrix) : List (Fin 6 × Fin 6) :=
  shapePatterns.getD (shapeKind B).val []

private theorem shapeTarget_mem (B : ShapeMatrix) : shapeTarget B ∈ shapePatterns := by
  unfold shapeTarget
  generalize shapeKind B = k
  fin_cases k <;> decide

private def shapeWalk (B : ShapeMatrix) : ℕ → List (Fin 6) → Fin 6 → List (Fin 6)
  | 0, _, _ => []
  | n + 1, seen, a =>
    a :: (match shapeVertices.find? (fun b => !seen.contains b && shapeAdj B a b) with
      | none => []
      | some b => shapeWalk B n (b :: seen) b)

private def shapeOrder (B : ShapeMatrix) : List (Fin 6) :=
  let main :=
    match shapeCentre B with
    | some a => a :: shapeVertices.filter (shapeAdj B a)
    | none =>
      let a :=
        match shapeVertices.find? (fun v => decide (shapeDegree B v = 1)) with
        | some v => v
        | none => (shapeVertices.find? (fun v => decide (0 < shapeDegree B v))).getD 0
      shapeWalk B 6 [a] a
  main ++ shapeVertices.filter (fun v => !main.contains v)

private def shapeLabel (B : ShapeMatrix) (a : Fin 6) : Fin 6 :=
  (shapeOrder B).getD a.val 0

private def shapeAnswer (B : ShapeMatrix) : Bool :=
  shapeVertices.all fun a => shapeVertices.all fun b =>
    decide ((shapeLabel B a = shapeLabel B b → a = b) ∧
      (shapeAdj B (shapeLabel B a) (shapeLabel B b) = true ↔
        (a,b) ∈ shapeTarget B ∨ (b,a) ∈ shapeTarget B))

private def shapeCodes : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private theorem shapeCode_mem (x : Fin 8) : x ∈ shapeCodes := by
  fin_cases x <;> decide

private def shapeChunk (x : Fin 8) : Bool :=
  shapeCodes.all fun y => shapeCodes.all fun z =>
    !shapePass (shapeBits x y z) || shapeAnswer (shapeBits x y z)

private theorem shapeChunk_zero : shapeChunk 0 = true := by decide
private theorem shapeChunk_one : shapeChunk 1 = true := by decide
private theorem shapeChunk_two : shapeChunk 2 = true := by decide
private theorem shapeChunk_three : shapeChunk 3 = true := by decide
private theorem shapeChunk_four : shapeChunk 4 = true := by decide
private theorem shapeChunk_five : shapeChunk 5 = true := by decide
private theorem shapeChunk_six : shapeChunk 6 = true := by decide
private theorem shapeChunk_seven : shapeChunk 7 = true := by decide

private theorem shapeChecked (x y z : Fin 8) :
    shapePass (shapeBits x y z) = true → shapeAnswer (shapeBits x y z) = true := by
  have h : shapeChunk x = true := by
    fin_cases x
    · exact shapeChunk_zero
    · exact shapeChunk_one
    · exact shapeChunk_two
    · exact shapeChunk_three
    · exact shapeChunk_four
    · exact shapeChunk_five
    · exact shapeChunk_six
    · exact shapeChunk_seven
  unfold shapeChunk at h
  exact shapeImp.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h y (shapeCode_mem y)) z (shapeCode_mem z))

theorem intersecting_matching_shapes : ∀ (F : SimpleGraph (Fin 6)) (L R S : Finset (Fin 6)), L.card = 3 → R.card = 3 → Disjoint L R → L ∪ R = univ → (∀ a b : Fin 6, F.Adj a b → (a ∈ L ∧ b ∈ R) ∨ (a ∈ R ∧ b ∈ L)) → let D := fun a b : Fin 6 => a ∈ S ∧ b ∈ S ∧ F.Adj a b; let E := (univ : Finset (Fin 6 × Fin 6)).filter (fun e => e.1 < e.2 ∧ D e.1 e.2); 3 ≤ E.card → (∀ a b : Fin 6, D a b → ∃ c : Fin 6, c ≠ a ∧ c ≠ b ∧ (D a c ∨ D b c)) → (∀ a b : Fin 6, D a b → ∃ c d e f : Fin 6, [a,b,c,d,e,f].Nodup ∧ F.Adj c d ∧ F.Adj e f) → (∀ a b c d : Fin 6, [a,b,c,d].Nodup → D a b → D b c → D c d → ¬ D d a) → ∃ p : Equiv.Perm (Fin 6), ∃ M ∈ ([[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,3),(3,4)],[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]] : List (List (Fin 6 × Fin 6))), ∀ a b : Fin 6, D (p a) (p b) ↔ (a,b) ∈ M ∨ (b,a) ∈ M := by
  classical
  intro F L R S hL hR hdis hcover hbi D E hE hnear hmatch hfour
  have hLc : Fintype.card ↥L = 3 := by simpa using hL
  have hRc : Fintype.card ↥R = 3 := by simpa using hR
  let l : Fin 3 ≃ ↥L := (Fintype.equivFinOfCardEq hLc).symm
  let r : Fin 3 ≃ ↥R := (Fintype.equivFinOfCardEq hRc).symm
  let X : Fin 3 → Fin 6 := fun i => (l i).val
  let Y : Fin 3 → Fin 6 := fun i => (r i).val
  have hX : Function.Injective X := fun _ _ h => l.injective (Subtype.ext h)
  have hY : Function.Injective Y := fun _ _ h => r.injective (Subtype.ext h)
  have hd {v : Fin 6} (hv : v ∈ L) (hw : v ∈ R) : False :=
    Finset.disjoint_left.mp hdis hv hw
  have hXY (i j : Fin 3) : X i ≠ Y j := by
    intro h
    have hv : X i ∈ R := h ▸ (r j).property
    exact hd (l i).property hv
  have hXL (a : Fin 6) (ha : a ∈ L) : ∃ i, a = X i :=
    ⟨l.symm ⟨a, ha⟩, by simp [X]⟩
  have hYR (a : Fin 6) (ha : a ∈ R) : ∃ j, a = Y j :=
    ⟨r.symm ⟨a, ha⟩, by simp [Y]⟩
  have hFX {i : Fin 3} {a : Fin 6} (h : F.Adj (X i) a) : ∃ j, a = Y j := by
    rcases hbi _ _ h with ⟨_, ha⟩ | ⟨hi, _⟩
    · exact hYR _ ha
    · exact (hd (l i).property hi).elim
  have hFY {j : Fin 3} {a : Fin 6} (h : F.Adj (Y j) a) : ∃ i, a = X i := by
    rcases hbi _ _ h with ⟨hj, _⟩ | ⟨_, ha⟩
    · exact (hd hj (r j).property).elim
    · exact hXL _ ha
  have hsym {a b : Fin 6} (h : D a b) : D b a := ⟨h.2.1, h.1, h.2.2.symm⟩
  have horient (a b : Fin 6) (h : F.Adj a b) :
      ∃ i j, F.Adj (X i) (Y j) ∧
        ((a = X i ∧ b = Y j) ∨ (b = X i ∧ a = Y j)) := by
    rcases hbi _ _ h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨i, hi⟩ := hXL _ ha
      obtain ⟨j, hj⟩ := hYR _ hb
      exact ⟨i, j, by simpa only [hi, hj] using h, Or.inl ⟨hi, hj⟩⟩
    · obtain ⟨i, hi⟩ := hXL _ hb
      obtain ⟨j, hj⟩ := hYR _ ha
      exact ⟨i, j, by simpa only [hi, hj] using h.symm, Or.inr ⟨hi, hj⟩⟩
  obtain ⟨x, hx⟩ := shapeRow (fun j => decide (D (X 0) (Y j)))
  obtain ⟨y, hy⟩ := shapeRow (fun j => decide (D (X 1) (Y j)))
  obtain ⟨z, hz⟩ := shapeRow (fun j => decide (D (X 2) (Y j)))
  let B := shapeBits x y z
  have hB (i j : Fin 3) : B i j = true ↔ D (X i) (Y j) := by
    fin_cases i <;> simp [B, shapeBits, hx, hy, hz]
  let sortEdge : Fin 3 × Fin 3 → Fin 6 × Fin 6 := fun e =>
    if X e.1 < Y e.2 then (X e.1, Y e.2) else (Y e.2, X e.1)
  have hem (i j : Fin 3) : (i,j) ∈ (shapeEdges B).toFinset ↔ D (X i) (Y j) := by
    simp [shapeEdges, shapePair_mem, hB]
  have hsub : E ⊆ (shapeEdges B).toFinset.image sortEdge := by
    rintro ⟨a, b⟩ hab
    have h := (Finset.mem_filter.mp hab).2
    change a < b ∧ D a b at h
    obtain ⟨i, j, _, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩ := horient a b h.2.2.2
    · have hlt : X i < Y j := by simpa only [ha, hb] using h.1
      refine Finset.mem_image.mpr ⟨(i,j), (hem i j).mpr ?_, ?_⟩
      · simpa only [ha, hb] using h.2
      · rw [ha, hb]
        simp [sortEdge, hlt]
    · have hlt : Y j < X i := by simpa only [ha, hb] using h.1
      refine Finset.mem_image.mpr ⟨(i,j), (hem i j).mpr ?_, ?_⟩
      · simpa only [ha, hb] using hsym h.2
      · rw [ha, hb]
        simp [sortEdge, not_lt_of_gt hlt]
  have himage : ((shapeEdges B).toFinset.image sortEdge).card ≤
      (shapeEdges B).toFinset.card := by
    apply Finset.card_image_le
  have hlist : (shapeEdges B).toFinset.card ≤ (shapeEdges B).length := by
    first | exact List.toFinset_card_le _ | exact List.toFinset_card_le | exact?
  have hcount : 3 ≤ (shapeEdges B).length :=
    hE.trans ((Finset.card_le_card hsub).trans (himage.trans hlist))
  have hmax (i j : Fin 3) (h : F.Adj (X i) (Y j)) : shapeMax B i j = true := by
    by_cases hi : X i ∈ S
    · by_cases hj : Y j ∈ S
      · have he := (hB i j).mpr ⟨hi, hj, h⟩
        simp [shapeMax, he]
      · have hz : (shapeRows.any fun k => B k j) = false :=
          shapeAny_false _ _ (fun k _ hk => hj ((hB k j).mp hk).2.1)
        simp [shapeMax, hz]
    · have hz : (shapeRows.any fun k => B i k) = false :=
        shapeAny_false _ _ (fun k _ hk => hi ((hB i k).mp hk).1)
      simp [shapeMax, hz]
  have hnear' (i j : Fin 3) (h : D (X i) (Y j)) : shapeNear B (i,j) = true := by
    obtain ⟨c, hci, hcj, (hc | hc)⟩ := hnear _ _ h
    · obtain ⟨k, hk⟩ := hFX hc.2.2
      have hjk : j ≠ k := fun e => hcj (hk.trans (congrArg Y e.symm))
      have he : B i k = true := (hB i k).mpr (by simpa only [hk] using hc)
      unfold shapeNear
      exact List.any_eq_true.mpr ⟨(i,k), shapePair_mem _, shapeAnd.mpr
        ⟨he, decide_eq_true_eq.mpr (Or.inl ⟨rfl, hjk⟩)⟩⟩
    · obtain ⟨k, hk⟩ := hFY hc.2.2
      have hik : i ≠ k := fun e => hci (hk.trans (congrArg X e.symm))
      have he : B k j = true := (hB k j).mpr (by simpa only [hk] using hsym hc)
      unfold shapeNear
      exact List.any_eq_true.mpr ⟨(k,j), shapePair_mem _, shapeAnd.mpr
        ⟨he, decide_eq_true_eq.mpr (Or.inr ⟨rfl, hik⟩)⟩⟩
  have hrect (i j : Fin 3) (h : D (X i) (Y j)) :
      (shapePairs.all fun f => !shapeRect B (i,j) f) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨k, m⟩ _
    apply shapeNot.mpr
    intro hr
    simp only [shapeRect, shapeAnd, decide_eq_true_eq, and_assoc] at hr
    obtain ⟨hik, hjm, h₁, h₂, h₃⟩ := hr
    have hn : [X i, Y m, X k, Y j].Nodup := by
      have hx' : X i ≠ X k := fun e => hik (hX e)
      have hy' : Y m ≠ Y j := fun e => hjm (hY e.symm)
      simp [List.nodup_cons, hXY, (hXY k m).symm, hx', hy']
    exact hfour _ _ _ _ hn ((hB i m).mp h₁) (hsym ((hB k m).mp h₂))
      ((hB k j).mp h₃) (hsym h)
  have hmate (i j : Fin 3) (h : D (X i) (Y j)) :
      (shapePairs.any (shapeMate B (i,j))) = true := by
    obtain ⟨c, d, e, f, hn, hcd, hef⟩ := hmatch _ _ h
    obtain ⟨k, m, hkm, h₁⟩ := horient c d hcd
    obtain ⟨u, v, huv, h₂⟩ := horient e f hef
    have hne : X i ≠ X k ∧ X i ≠ X u ∧ X k ≠ X u ∧
        Y j ≠ Y m ∧ Y j ≠ Y v ∧ Y m ≠ Y v := by
      rcases h₁ with ⟨hc, hd'⟩ | ⟨hd', hc⟩ <;>
        rcases h₂ with ⟨he, hf⟩ | ⟨hf, he⟩ <;>
        simp [List.nodup_cons, hc, hd', he, hf, and_assoc] at hn <;> tauto
    obtain ⟨hik, hiu, hku, hjm, hjv, hmv⟩ := hne
    have hik' : i ≠ k := fun h' => hik (congrArg X h')
    have hjm' : j ≠ m := fun h' => hjm (congrArg Y h')
    have ht₁ := shapeThird_eq i k u hik' (fun h' => hiu (congrArg X h'))
      (fun h' => hku (congrArg X h'))
    have ht₂ := shapeThird_eq j m v hjm' (fun h' => hjv (congrArg Y h'))
      (fun h' => hmv (congrArg Y h'))
    refine List.any_eq_true.mpr ⟨(k,m), shapePair_mem _, ?_⟩
    simp [shapeMate, hik', hjm', ht₁, ht₂, hmax k m hkm, hmax u v huv]
  have hpass : shapePass B = true := by
    unfold shapePass
    refine shapeAnd.mpr ⟨decide_eq_true_eq.mpr hcount, List.all_eq_true.mpr ?_⟩
    rintro ⟨i, j⟩ _
    apply shapeImp.mpr
    intro he
    have h := (hB i j).mp he
    exact shapeAnd.mpr ⟨hnear' i j h, shapeAnd.mpr ⟨hrect i j h, hmate i j h⟩⟩
  have hans : shapeAnswer B = true := shapeChecked x y z hpass
  simp only [shapeAnswer, List.all_eq_true, decide_eq_true_eq] at hans
  let qf : Fin 6 → Fin 6 := fun a =>
    if h : a.val < 3 then X ⟨a.val, h⟩ else Y ⟨a.val - 3, by omega⟩
  have ql (i : Fin 3) : qf (shapeLeft i) = X i := by
    simp [qf, shapeLeft, i.isLt]
  have qr (j : Fin 3) : qf (shapeRight j) = Y j := by
    have hj : ¬ j.val + 3 < 3 := by omega
    simp [qf, shapeRight, hj]
  have hqi : Function.Injective qf := by
    intro a b hab
    rcases shapeSplit a with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases shapeSplit b with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      simp only [hi, hj, ql, qr] at hab
    · exact hi.trans ((congrArg shapeLeft (hX hab)).trans hj.symm)
    · exact (hXY i j hab).elim
    · exact (hXY j i hab.symm).elim
    · exact hi.trans ((congrArg shapeRight (hY hab)).trans hj.symm)
  have hqs : Function.Surjective qf := by
    intro a
    have ha : a ∈ L ∪ R := by rw [hcover]; exact Finset.mem_univ a
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨i, hi⟩ := hXL _ ha
      exact ⟨shapeLeft i, (ql i).trans hi.symm⟩
    · obtain ⟨j, hj⟩ := hYR _ ha
      exact ⟨shapeRight j, (qr j).trans hj.symm⟩
  have hnorm (a b : Fin 6) : shapeAdj B a b = true ↔ D (qf a) (qf b) := by
    rcases shapeSplit a with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases shapeSplit b with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      simp only [hi, hj, ql, qr, shapeAdj_LL, shapeAdj_LR, shapeAdj_RL, shapeAdj_RR]
    · constructor
      · simp
      · intro h
        obtain ⟨k, hk⟩ := hFX h.2.2
        exact (hXY j k hk).elim
    · exact hB i j
    · exact (hB j i).trans ⟨hsym, hsym⟩
    · constructor
      · simp
      · intro h
        obtain ⟨k, hk⟩ := hFY h.2.2
        exact (hXY k j hk.symm).elim
  have hpi : Function.Injective (shapeLabel B) := by
    intro a b hab
    exact (hans a (shapeVertex_mem a) b (shapeVertex_mem b)).1 hab
  have hps : Function.Surjective (shapeLabel B) := by
    first
    | exact Finite.surjective_of_injective hpi
    | exact Finite.surjective_of_injective _ hpi
    | exact (Finite.injective_iff_surjective).mp hpi
    | exact (Finite.injective_iff_surjective (f := shapeLabel B)).mp hpi
  let p := Equiv.ofBijective (shapeLabel B) ⟨hpi, hps⟩
  let q := Equiv.ofBijective qf ⟨hqi, hqs⟩
  refine ⟨p.trans q, shapeTarget B, shapeTarget_mem B, ?_⟩
  intro a b
  change D (qf (shapeLabel B a)) (qf (shapeLabel B b)) ↔ _
  exact (hnorm _ _).symm.trans (hans a (shapeVertex_mem a) b (shapeVertex_mem b)).2

end PaperFour.IntersectingMatchingShapes

#print axioms PaperFour.IntersectingMatchingShapes.intersecting_matching_shapes
