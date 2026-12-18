import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.FaceBags
import PaperFour.FaceContacts
import PaperFour.FaceMinor
import PaperFour.TriangleRooted
import PaperFour.TriangleColour

namespace PaperFour.TriangleCommonBoundAtCutFromFacialData
open C21 C21.Graph Finset
open scoped Classical
private theorem common_cut_small_cover (G : Graph) (hconn : KConnected 7 G)
    (x : Fin G.n) (D : Finset (Fin G.n)) (hd : D.card ≤ 5)
    (hcover : ∀ y, G.graph.Adj x y → y ∈ D) : False := by
  classical
  let E := insert x D
  have he : E.card ≤ 6 := by
    have hle : E.card ≤ D.card + 1 := Finset.card_insert_le _ _
    omega
  have hn : 7 < G.n := hconn.1
  have hne : ¬ (Finset.univ : Finset (Fin G.n)) ⊆ E := by
    intro h
    have hle := Finset.card_le_card h
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨b, _, hb⟩ := Finset.not_subset.mp hne
  have hb' : b ≠ x ∧ b ∉ D := by simpa [E] using hb
  have hsep : G.Separated ({x} : Finset (Fin G.n)) {b} := by
    refine ⟨?_, ?_⟩
    · simp [hb'.1, Ne.symm hb'.1]
    · intro u hu v hv huv
      have eu := Finset.mem_singleton.mp hu
      have ev := Finset.mem_singleton.mp hv
      exact hb'.2 (hcover b (by simpa only [eu, ev] using huv))
  have hsub : G.boundary ({x} : Finset (Fin G.n)) ⊆ D := by
    intro y hy
    apply hcover
    first
    | have hh := (mem_vertexBoundary G.graph {x} y).mp hy
      obtain ⟨u, hu, e⟩ := hh.2
      simpa only [Finset.mem_singleton.mp hu] using e
    | simp [C21.Graph.boundary, C21.Graph.neighbours, vertexBoundary] at hy
      first
      | exact hy.1
      | exact hy.2
      | exact hy.1.symm
      | exact hy.2.symm
      | aesop
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] at hy ⊢
      aesop
    | exact?
  have hs := hconn.2 {x} {b} (by simp) (by simp) hsep
  have hle := Finset.card_le_card hsub
  omega

private theorem common_cut_extend_colouring (G : Graph) (y z : Fin G.n)
    (f : Fin G.n → Fin 4)
    (hf : ∀ a, a ≠ y → a ≠ z → ∀ b, b ≠ y → b ≠ z →
      G.graph.Adj a b → f a ≠ f b) : G.graph.Colorable 6 := by
  first
  | exact PaperFour.TriangleColour.triangle_colour G y z ⟨f, hf⟩
  | let F : Fin G.n → Fin 6 := fun a =>
      if a = y then 4 else if a = z then 5 else ⟨(f a).val, by omega⟩
    have hF : ∀ ⦃a b⦄, G.graph.Adj a b → F a ≠ F b := by
      intro a b e he
      have hv := congrArg Fin.val he
      have ha := (f a).isLt
      have hb := (f b).isLt
      by_cases hay : a = y <;> by_cases haz : a = z <;>
        by_cases hby : b = y <;> by_cases hbz : b = z <;>
        norm_num [F, hay, haz, hby, hbz] at hv <;>
        first
        | exact e.ne (hay.trans hby.symm)
        | exact e.ne (haz.trans hbz.symm)
        | exact hf a hay haz b hby hbz e (Fin.ext hv)
        | omega
    first
    | exact ⟨SimpleGraph.Coloring.mk F hF⟩
    | exact ⟨⟨F, hF⟩⟩

private theorem common_cut_rim_forward (G : Graph) {m : ℕ}
    (q : Fin m → Fin G.n)
    (edge : ∀ i j : Fin m, (i.val + 1) % m = j.val → G.graph.Adj (q i) (q j))
    (B : Finset (Fin G.n)) (l h : ℕ) (hlh : l ≤ h) (hh : h < m)
    (hall : ∀ k : Fin m, l ≤ k.val → k.val ≤ h → q k ∈ B) :
    Within G.graph (fun x => x ∈ B)
      (q ⟨l, lt_of_le_of_lt hlh hh⟩) (q ⟨h, hh⟩) := by
  induction h with
  | zero =>
      have he : l = 0 := by omega
      subst l
      exact .refl (hall ⟨0, hh⟩ le_rfl le_rfl)
  | succ h ih =>
      by_cases hle : l ≤ h
      · have hlt : h < m := lt_trans (Nat.lt_succ_self h) hh
        have p := ih hle hlt (fun k hk hk' => hall k hk (le_trans hk' (Nat.le_succ h)))
        exact .step p
          (edge ⟨h, hlt⟩ ⟨h.succ, hh⟩ (Nat.mod_eq_of_lt hh))
          (hall ⟨h.succ, hh⟩ hlh le_rfl)
      · have he : l = h.succ := by omega
        subst l
        exact .refl (hall ⟨h.succ, hh⟩ le_rfl le_rfl)
private theorem common_cut_facial_side (G : Graph) (t : Fin 3 → Fin G.n)
    (hconn : KConnected 7 G) {m : ℕ} (hm : 4 ≤ m)
    (q : Fin m → Fin G.n) (havoid : ∀ i j, q i ≠ t j)
    (hcycle : ∀ i j, G.graph.Adj (q i) (q j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    (hZ : let Z := univ \ (univ.image q ∪ univ.image t)
          ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun x => x ∈ Z) u v) :
    let C := univ.image q
    let Z := univ \ (C ∪ univ.image t)
    Disjoint C Z ∧ Z.Nonempty ∧
      (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun x => x ∈ Z) u v) ∧
      (∀ j : Fin 3, t j ∉ C ∧ t j ∉ Z) ∧
      ∀ x ∈ C, ∃ z ∈ Z, G.graph.Adj x z := by
  classical
  let C := univ.image q
  let Z := univ \ (C ∪ univ.image t)
  let last : Fin m := ⟨m - 1, by omega⟩
  let next (k : Fin m) : Fin m := ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prev (k : Fin m) : Fin m :=
    if k.val = 0 then last else ⟨k.val - 1, by have := k.isLt; omega⟩
  have prev_of (k l : Fin m) (e : (l.val + 1) % m = k.val) : l = prev k := by
    have hl := l.isLt
    apply Fin.ext
    by_cases hlt : l.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at e
      have hk : k.val ≠ 0 := by omega
      simp [prev, hk] <;> omega
    · have he : l.val + 1 = m := by omega
      rw [he, Nat.mod_self] at e
      have hk : k.val = 0 := e.symm
      simp [prev, hk, last] <;> omega
  have contact (x : Fin G.n) (hx : x ∈ C) : ∃ z ∈ Z, G.graph.Adj x z := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    by_contra! hn
    let D := insert (q (next k)) (insert (q (prev k)) (univ.image t))
    have htri : (univ.image t).card ≤ 3 := by
      calc
        _ ≤ (univ : Finset (Fin 3)).card := Finset.card_image_le
        _ = 3 := by simp
    have hd : D.card ≤ 5 := by
      have h₁ : D.card ≤ (insert (q (prev k)) (univ.image t)).card + 1 :=
        Finset.card_insert_le _ _
      have h₂ : (insert (q (prev k)) (univ.image t)).card ≤
          (univ.image t).card + 1 := Finset.card_insert_le _ _
      omega
    apply common_cut_small_cover G hconn (q k) D hd
    intro y hy
    by_cases hyC : y ∈ C
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hyC
      rcases (hcycle k l).1 hy with e | e
      · have he : next k = l := Fin.ext e
        simp [D, he]
      · have he : l = prev k := prev_of k l e
        simp [D, he]
    · by_cases hyt : y ∈ univ.image t
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyt)
      · have hyZ : y ∈ Z := by simp [Z, hyC, hyt]
        exact (hn y hyZ hy).elim
  change Disjoint C Z ∧ Z.Nonempty ∧
    (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun x => x ∈ Z) u v) ∧
    (∀ j : Fin 3, t j ∉ C ∧ t j ∉ Z) ∧
    ∀ x ∈ C, ∃ z ∈ Z, G.graph.Adj x z
  refine ⟨?_, ?_, hZ, ?_, contact⟩
  · rw [Finset.disjoint_left]
    intro x hx hz
    simpa [Z, hx] using hz
  · let k : Fin m := ⟨0, by omega⟩
    obtain ⟨z, hz, _⟩ := contact (q k) (Finset.mem_image_of_mem q (Finset.mem_univ k))
    exact ⟨z, hz⟩
  · intro j
    constructor
    · intro hj
      obtain ⟨k, _, e⟩ := Finset.mem_image.mp hj
      exact havoid k j e
    · have hj : t j ∈ univ.image t := Finset.mem_image_of_mem t (Finset.mem_univ j)
      simp [Z, hj]
private theorem common_cut_facial_minor (G : Graph) (t : Fin 3 → Fin G.n)
    (ht : ∀ i j, i ≠ j → G.graph.Adj (t i) (t j))
    (hconn : KConnected 7 G) {m : ℕ} (hm : 4 ≤ m)
    (q : Fin m → Fin G.n) (hq : Function.Injective q)
    (havoid : ∀ i j, q i ≠ t j)
    (hcycle : ∀ i j, G.graph.Adj (q i) (q j) ↔
      (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    (a b c : Fin m) (hab : a.val < b.val) (hbc : b.val < c.val)
    (ha : ∀ j, G.graph.Adj (t j) (q a))
    (hb : ∀ j, G.graph.Adj (t j) (q b))
    (hc : ∀ j, G.graph.Adj (t j) (q c))
    (hZ : let Z := univ \ (univ.image q ∪ univ.image t)
          ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun x => x ∈ Z) u v)
    (hTZ : let Z := univ \ (univ.image q ∪ univ.image t)
           ∀ j, ∃ z ∈ Z, G.graph.Adj (t j) z) :
    IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  let C := univ.image q
  let Z := univ \ (C ∪ univ.image t)
  let first : Fin m := ⟨0, by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  let part (k : Fin m) : Fin 3 :=
    if k.val < a.val ∨ c.val ≤ k.val then 2 else if k.val < b.val then 0 else 1
  let U (i : Fin 3) := (univ.filter (fun k => part k = i)).image q
  have mem (i : Fin 3) (k : Fin m) : q k ∈ U i ↔ part k = i := by
    constructor
    · intro hk
      obtain ⟨l, hl, e⟩ := Finset.mem_image.mp hk
      simpa only [hq e] using (Finset.mem_filter.mp hl).2
    · intro hk
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have mem0 (k : Fin m) : q k ∈ U 0 ↔ a.val ≤ k.val ∧ k.val < b.val := by
    rw [mem]
    unfold part
    split_ifs with h h'
    · have hn : ¬ (a.val ≤ k.val ∧ k.val < b.val) := by omega
      exact ⟨fun e => ((by decide : (2 : Fin 3) ≠ 0) e).elim, fun hm => (hn hm).elim⟩
    · exact ⟨fun _ => ⟨by omega, h'⟩, fun _ => rfl⟩
    · exact ⟨fun e => ((by decide : (1 : Fin 3) ≠ 0) e).elim, fun hm => (h' hm.2).elim⟩
  have mem1 (k : Fin m) : q k ∈ U 1 ↔ b.val ≤ k.val ∧ k.val < c.val := by
    rw [mem]
    unfold part
    split_ifs with h h'
    · have hn : ¬ (b.val ≤ k.val ∧ k.val < c.val) := by omega
      exact ⟨fun e => ((by decide : (2 : Fin 3) ≠ 1) e).elim, fun hm => (hn hm).elim⟩
    · have hn : ¬ (b.val ≤ k.val ∧ k.val < c.val) := by omega
      exact ⟨fun e => ((by decide : (0 : Fin 3) ≠ 1) e).elim, fun hm => (hn hm).elim⟩
    · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => rfl⟩
  have mem2 (k : Fin m) : q k ∈ U 2 ↔ c.val ≤ k.val ∨ k.val < a.val := by
    rw [mem]
    unfold part
    split_ifs with h h'
    · exact ⟨fun _ => h.symm, fun _ => rfl⟩
    · exact ⟨fun e => ((by decide : (0 : Fin 3) ≠ 2) e).elim, fun hm => (h hm.symm).elim⟩
    · exact ⟨fun e => ((by decide : (1 : Fin 3) ≠ 2) e).elim, fun hm => (h hm.symm).elim⟩
  have ua := (mem0 a).2 ⟨le_rfl, hab⟩
  have ub := (mem1 b).2 ⟨le_rfl, hbc⟩
  have uc := (mem2 c).2 (Or.inl le_rfl)
  have hl : c.val ≤ last.val := by
    have hlt := c.isLt
    change c.val ≤ m - 1
    omega
  have edge (k l : Fin m) (e : (k.val + 1) % m = l.val) :
      G.graph.Adj (q k) (q l) := (hcycle k l).2 (Or.inl e)
  have wrap : G.graph.Adj (q last) (q first) := by
    apply edge
    change (m - 1 + 1) % m = 0
    have he : m - 1 + 1 = m := by omega
    rw [he, Nat.mod_self]
  have walk (i : Fin 3) (l k : Fin m) (hlk : l.val ≤ k.val)
      (h : ∀ v : Fin m, l.val ≤ v.val → v.val ≤ k.val → q v ∈ U i) :
      Within G.graph (fun x => x ∈ U i) (q l) (q k) :=
    common_cut_rim_forward G q edge (U i) l.val k.val hlk k.isLt h
  have path0 (k : Fin m) (hk : q k ∈ U 0) :
      Within G.graph (fun x => x ∈ U 0) (q a) (q k) := by
    obtain ⟨hka, hkb⟩ := (mem0 k).1 hk
    exact walk 0 a k hka (fun v h₁ h₂ => (mem0 v).2 ⟨h₁, lt_of_le_of_lt h₂ hkb⟩)
  have path1 (k : Fin m) (hk : q k ∈ U 1) :
      Within G.graph (fun x => x ∈ U 1) (q b) (q k) := by
    obtain ⟨hkb, hkc⟩ := (mem1 k).1 hk
    exact walk 1 b k hkb (fun v h₁ h₂ => (mem1 v).2 ⟨h₁, lt_of_le_of_lt h₂ hkc⟩)
  have path2 (k : Fin m) (hk : q k ∈ U 2) :
      Within G.graph (fun x => x ∈ U 2) (q c) (q k) := by
    rcases (mem2 k).1 hk with hkc | hka
    · exact walk 2 c k hkc (fun v h₁ _ => (mem2 v).2 (Or.inl h₁))
    · have p := walk 2 c last hl (fun v h₁ _ => (mem2 v).2 (Or.inl h₁))
      have hf : q first ∈ U 2 := (mem2 first).2 (Or.inr (by
        change 0 < a.val
        omega))
      have p' := walk 2 first k (Nat.zero_le k.val)
        (fun v _ hv => (mem2 v).2 (Or.inr (lt_of_le_of_lt hv hka)))
      exact (p.step wrap hf).trans p'
  have info (i : Fin 3) (k : Fin m) (hk : q k ∈ U i)
      (hr : ∀ j, G.graph.Adj (t j) (q k))
      (p : ∀ l : Fin m, q l ∈ U i →
        Within G.graph (fun x => x ∈ U i) (q k) (q l)) :
      U i ⊆ C ∧ (U i).Nonempty ∧
        (∀ u ∈ U i, ∀ v ∈ U i, Within G.graph (fun x => x ∈ U i) u v) ∧
        ∃ u ∈ U i, ∀ j, G.graph.Adj (t j) u := by
    refine ⟨?_, ⟨q k, hk⟩, ?_, ⟨q k, hk, hr⟩⟩
    · intro u hu
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image_of_mem q (Finset.mem_univ l)
    · intro u hu v hv
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨l', _, rfl⟩ := Finset.mem_image.mp hv
      exact (p l hu).reverse.trans (p l' hv)
  have before (k : Fin m) (hk : 0 < k.val) :
      ∃ l : Fin m, l.val + 1 = k.val ∧ G.graph.Adj (q l) (q k) := by
    have hlt := k.isLt
    let l : Fin m := ⟨k.val - 1, by omega⟩
    have he : l.val + 1 = k.val := by
      change k.val - 1 + 1 = k.val
      omega
    exact ⟨l, he, edge l k (by rw [he, Nat.mod_eq_of_lt hlt])⟩
  have e01 : ∃ x ∈ U 0, ∃ y ∈ U 1, G.graph.Adj x y := by
    obtain ⟨l, hlb, e⟩ := before b (by omega)
    exact ⟨q l, (mem0 l).2 (by omega), q b, ub, e⟩
  have e12 : ∃ x ∈ U 1, ∃ y ∈ U 2, G.graph.Adj x y := by
    obtain ⟨l, hlc, e⟩ := before c (by omega)
    exact ⟨q l, (mem1 l).2 (by omega), q c, uc, e⟩
  have e20 : ∃ x ∈ U 2, ∃ y ∈ U 0, G.graph.Adj x y := by
    by_cases h : a.val = 0
    · have ea : first = a := Fin.ext h.symm
      exact ⟨q last, (mem2 last).2 (Or.inl hl), q a, ua, by simpa only [ea] using wrap⟩
    · obtain ⟨l, hla, e⟩ := before a (by omega)
      exact ⟨q l, (mem2 l).2 (Or.inr (by omega)), q a, ua, e⟩
  have flip {i j : Fin 3} (h : ∃ x ∈ U i, ∃ y ∈ U j, G.graph.Adj x y) :
      ∃ y ∈ U j, ∃ x ∈ U i, G.graph.Adj y x := by
    obtain ⟨x, hx, y, hy, e⟩ := h
    exact ⟨y, hy, x, hx, e.symm⟩
  apply PaperFour.FaceMinor.face_minor G t C Z U ht
  · constructor
    · intro i
      fin_cases i
      · exact info 0 a ua ha path0
      · exact info 1 b ub hb path1
      · exact info 2 c uc hc path2
    · intro i j hij
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hij (((mem i k).1 hx).symm.trans ((mem j k).1 hy))
      · fin_cases i <;> fin_cases j <;>
          first
          | exact (hij rfl).elim
          | exact e01
          | exact e12
          | exact e20
          | exact flip e01
          | exact flip e12
          | exact flip e20
  · exact common_cut_facial_side G t hconn hm q havoid hcycle hZ
  · exact hTZ
theorem triangle_common_bound_at_cut_from_facial_data : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → (∀ r : Fin 4 → Fin G.n, Function.Injective r → (∀ i j, G.graph.Adj (t i) (r j)) → (∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, (∀ j, M.bag j (r j)) ∧ (∀ i j, ¬ M.bag j (t i))) ∨ (∃ m : ℕ, ∃ q : Fin m → Fin G.n, 4 ≤ m ∧ Function.Injective q ∧ (∀ i j, q i ≠ t j) ∧ (∀ j, ∃ i, q i = r j) ∧ (∀ i j, G.graph.Adj (q i) (q j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧ (let Z : Finset (Fin G.n) := univ \ ((univ.image q) ∪ (univ.image t)); (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i : Fin 3, (∀ z ∈ Z, ¬ G.graph.Adj (t i) z) → ∃ f : Fin G.n → Fin 4, ∀ a, (∀ j, j ≠ i → a ≠ t j) → ∀ b, (∀ j, j ≠ i → b ≠ t j) → G.graph.Adj a b → f a ≠ f b)))) → ∀ R : Finset (Fin G.n), (∀ x ∈ R, ∀ i, G.graph.Adj (t i) x) → R.card ≤ 3 := by
  classical
  intro G T t hcrit hconn hT hcut ht hinput R hR
  by_contra hn
  have hlarge : 4 ≤ R.card := by omega
  let e : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (by simp)
  let idx (i : Fin 4) : Fin R.card := ⟨i.val, lt_of_lt_of_le i.isLt hlarge⟩
  let r (i : Fin 4) : Fin G.n := (e.symm (idx i)).val
  have hr : Function.Injective r := by
    intro i j hij
    have he : e.symm (idx i) = e.symm (idx j) := Subtype.ext hij
    have hidx : idx i = idx j := e.symm.injective he
    have hv := congrArg (fun v : Fin R.card => v.val) hidx
    change i.val = j.val at hv
    exact Fin.ext hv
  have hra (i : Fin 3) (j : Fin 4) : G.graph.Adj (t i) (r j) :=
    hR (r j) (e.symm (idx j)).property i
  have hno := PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
    G T hcrit hT hcut
  rcases hinput r hr hra with hroot | ⟨m, q, hm, hq, hav, hcontain, hcycle, hZ, hcolour⟩
  · exact hno (PaperFour.TriangleRooted.triangle_rooted G t r ht hr hra hroot)
  · let Z := univ \ (univ.image q ∪ univ.image t)
    by_cases hbad : ∃ i : Fin 3, ∀ z ∈ Z, ¬ G.graph.Adj (t i) z
    · obtain ⟨i, hi⟩ := hbad
      obtain ⟨f, hf⟩ := hcolour i hi
      have extend (y z : Fin 3) (h : ∀ j, j ≠ i → j = y ∨ j = z) :
          G.graph.Colorable 6 := by
        apply common_cut_extend_colouring G (t y) (t z) f
        have keep (v : Fin G.n) (hy : v ≠ t y) (hz : v ≠ t z) :
            ∀ j, j ≠ i → v ≠ t j := by
          intro j hj
          rcases h j hj with he | he
          · simpa only [he] using hy
          · simpa only [he] using hz
        intro a hay haz b hby hbz hab
        exact hf a (keep a hay haz) b (keep b hby hbz) hab
      have hcol : G.graph.Colorable 6 := by
        fin_cases i
        · apply extend 1 2
          intro j hj
          fin_cases j <;> first | exact (hj rfl).elim | exact Or.inl rfl | exact Or.inr rfl
        · apply extend 0 2
          intro j hj
          fin_cases j <;> first | exact (hj rfl).elim | exact Or.inl rfl | exact Or.inr rfl
        · apply extend 0 1
          intro j hj
          fin_cases j <;> first | exact (hj rfl).elim | exact Or.inl rfl | exact Or.inr rfl
      have hnot : ¬ G.graph.Colorable 6 := by
        first
        | exact hcrit.1
        | exact hcrit.2.1
        | exact hcrit.2.2.1
        | cases hcrit <;> assumption
        | unfold SevenColour.CriticalAt at hcrit
          tauto
        | exact?
      exact hnot hcol
    · have hTZ : ∀ i, ∃ z ∈ Z, G.graph.Adj (t i) z := by
        intro i
        by_contra! hi
        exact hbad ⟨i, hi⟩
      obtain ⟨k₀, hk₀⟩ := hcontain 0
      obtain ⟨k₁, hk₁⟩ := hcontain 1
      obtain ⟨k₂, hk₂⟩ := hcontain 2
      have distinct (j l : Fin 4) (hjl : j ≠ l) (k k' : Fin m)
          (h : q k = r j) (h' : q k' = r l) : k.val ≠ k'.val := by
        intro he
        refine hjl (hr ?_)
        rw [← h, ← h', show k = k' from Fin.ext he]
      have d01 := distinct 0 1 (by decide) k₀ k₁ hk₀ hk₁
      have d02 := distinct 0 2 (by decide) k₀ k₂ hk₀ hk₂
      have d12 := distinct 1 2 (by decide) k₁ k₂ hk₁ hk₂
      have root (j : Fin 4) (k : Fin m) (hk : q k = r j) :
          ∀ i, G.graph.Adj (t i) (q k) := by
        intro i
        rw [hk]
        exact hra i j
      obtain ⟨a, b, c, hab, hbc, ha, hb, hc⟩ :
          ∃ a b c : Fin m, a.val < b.val ∧ b.val < c.val ∧
            (∀ i, G.graph.Adj (t i) (q a)) ∧
            (∀ i, G.graph.Adj (t i) (q b)) ∧
            (∀ i, G.graph.Adj (t i) (q c)) := by
        have h₀ := root 0 k₀ hk₀
        have h₁ := root 1 k₁ hk₁
        have h₂ := root 2 k₂ hk₂
        by_cases h01 : k₀.val < k₁.val
        · by_cases h12 : k₁.val < k₂.val
          · exact ⟨k₀, k₁, k₂, h01, h12, h₀, h₁, h₂⟩
          · by_cases h02 : k₀.val < k₂.val
            · exact ⟨k₀, k₂, k₁, h02, by omega, h₀, h₂, h₁⟩
            · exact ⟨k₂, k₀, k₁, by omega, h01, h₂, h₀, h₁⟩
        · by_cases h02 : k₀.val < k₂.val
          · exact ⟨k₁, k₀, k₂, by omega, h02, h₁, h₀, h₂⟩
          · by_cases h12 : k₁.val < k₂.val
            · exact ⟨k₁, k₂, k₀, h12, by omega, h₁, h₂, h₀⟩
            · exact ⟨k₂, k₁, k₀, by omega, by omega, h₂, h₁, h₀⟩
      exact hno (common_cut_facial_minor G t ht hconn hm q hq hav hcycle
        a b c hab hbc ha hb hc hZ hTZ)

end PaperFour.TriangleCommonBoundAtCutFromFacialData

#print axioms PaperFour.TriangleCommonBoundAtCutFromFacialData.triangle_common_bound_at_cut_from_facial_data
