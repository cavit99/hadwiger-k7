import PaperFour.Glue
import PaperFour.ReachBlock
import PaperFour.IntervalSide

namespace PaperFour.TransferReferencePaths
open C21 C21.Graph Finset
open scoped Classical
private def referenceFlip (i j a : Fin 6) : Fin 6 :=
  if a = i then j else if a = j then i else a

@[simp] private theorem referenceFlip_left (i j : Fin 6) :
    referenceFlip i j i = j := by
  simp [referenceFlip]

@[simp] private theorem referenceFlip_right (i j : Fin 6) :
    referenceFlip i j j = i := by
  by_cases h : j = i <;> simp [referenceFlip, h]

private theorem referenceFlip_injective (i j : Fin 6) :
    Function.Injective (referenceFlip i j) := by
  have h (a : Fin 6) : referenceFlip i j (referenceFlip i j a) = a := by
    by_cases hi : a = i
    · rw [hi, referenceFlip_left, referenceFlip_right]
    by_cases hj : a = j
    · rw [hj, referenceFlip_right, referenceFlip_left]
    simp [referenceFlip, hi, hj]
  intro a b hab
  simpa only [h] using congrArg (referenceFlip i j) hab

private noncomputable def referenceSwitch {V : Type*} (e : V → Fin 6)
    (P : V → Prop) (i j : Fin 6) (x : V) : Fin 6 := by
  classical
  exact if P x then referenceFlip i j (e x) else e x

private theorem referenceSwitch_proper (G : Graph) (D : Finset (Fin G.n))
    (e : Fin G.n → Fin 6) (P : Fin G.n → Prop) (i j : Fin 6)
    (he : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → e x ≠ e y)
    (hP : ∀ x ∈ D, P x → ∀ y ∈ D, ¬ P y → G.graph.Adj x y →
      e y ≠ i ∧ e y ≠ j) :
    ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y →
      referenceSwitch e P i j x ≠ referenceSwitch e P i j y := by
  classical
  intro x hx y hy hxy H
  apply he x hx y hy hxy
  by_cases hPx : P x <;> by_cases hPy : P y
  · apply referenceFlip_injective i j
    simpa only [referenceSwitch, if_pos hPx, if_pos hPy] using H
  · obtain ⟨hi, hj⟩ := hP x hx hPx y hy hPy hxy
    have hy' : referenceFlip i j (e y) = e y := by simp [referenceFlip, hi, hj]
    apply referenceFlip_injective i j
    simpa only [referenceSwitch, if_pos hPx, if_neg hPy, hy'] using H
  · obtain ⟨hi, hj⟩ := hP y hy hPy x hx hPx hxy.symm
    have hx' : referenceFlip i j (e x) = e x := by simp [referenceFlip, hi, hj]
    apply referenceFlip_injective i j
    simpa only [referenceSwitch, if_neg hPx, if_pos hPy, hx'] using H
  · simpa only [referenceSwitch, if_neg hPx, if_neg hPy] using H

private theorem referenceFlip_g_pair (s a : Fin 6) (hs : s = 1 ∨ s = 5) :
    (referenceFlip 5 s a = 2 ∨ referenceFlip 5 s a = 0) ↔ a = 2 ∨ a = 0 := by
  rcases hs with hs | hs <;> rw [hs] <;> fin_cases a <;> decide

theorem transfer_reference_paths : ∀ (G : Graph) (A B T R L : Finset (Fin G.n)) (p q z t u v c h : Fin G.n) (C : Fin G.n → Finset (Fin G.n)) (f g k : Fin G.n → Fin 6), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → [p,q,z,t,u,v,c].Nodup → ({p,q,z,t,u,v,c} : Finset (Fin G.n)) = T → let U : Finset (Fin G.n) := {u,v,c}; let b := if h = u then v else u; let proper := fun (X : Finset (Fin G.n)) (d : Fin G.n → Fin 6) => ∀ x ∈ X ∪ T, ∀ y ∈ X ∪ T, G.graph.Adj x y → d x ≠ d y; let fixed := fun d : Fin G.n → Fin 6 => d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3; let touch := fun X Y : Finset (Fin G.n) => ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y; h ∈ ({u,v} : Finset (Fin G.n)) → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ w ∈ U, C w ∩ T = {w} ∧ C w ⊆ (A ∪ T) \ (R ∪ L) ∧ (∀ x ∈ C w, ∀ y ∈ A ∪ T, y ∉ C w → G.graph.Adj x y → y ∈ R ∪ L)) → (∀ w ∈ U, ∀ w' ∈ U, w ≠ w' → Disjoint (C w) (C w')) → ¬ touch (C c) (L.erase z) → proper A f → fixed f → (∀ w ∈ U, f w = 0) → (∀ x ∈ R, f x = 1 ∨ f x = 4) → (∀ x ∈ L, f x = 2 ∨ f x = 3) → proper B g → proper B k → fixed g → fixed k → g h = 2 → (g b = 1 ∨ g b = 5) → g c ∈ ({0,1,3,5} : Finset (Fin 6)) → k v = 3 → k u = (if h = u then 0 else 5) → k c ∈ ({0,1,5} : Finset (Fin 6)) → (g b = 1 → ¬ touch (C b) R) → ((g c = 1 ∨ k c = 1) → ¬ touch (C c) R) → ∃ d : Fin G.n → Fin 6, proper A d ∧ (∀ x, x ∉ C b → x ∉ C c → d x = f x) ∧ d h = 0 ∧ d b = 5 ∧ d c = 5 ∧ Within G.graph (fun x => x ∈ A ∪ T ∧ x ∉ R ∧ x ∉ C c ∧ (d x = 2 ∨ d x = 0)) z h ∧ Within G.graph (fun x => x ∈ A ∪ T ∧ x ∉ R ∧ x ∉ C c ∧ (d x = 3 ∨ d x = d v)) t v := by
  classical
  intro G A B T R L p q z t u v c h C f g k hcrit hsep hT hnod hlist
  intro U b proper fixed touch hh hRT hLT hC _ hnoc hf hff hfU hfR hfL
  intro hg hk hgf hkf hgh hgb hgc hkv hku hkc hgbR hgcR
  obtain ⟨hfp, hfq, hfz, hft⟩ := hff
  obtain ⟨hgp, hgq, hgz, hgt⟩ := hgf
  obtain ⟨hkp, hkq, hkz, hkt⟩ := hkf
  have huv : u ≠ v := by simp [List.nodup_cons] at hnod; tauto
  have huc : u ≠ c := by simp [List.nodup_cons] at hnod; tauto
  have hvc : v ≠ c := by simp [List.nodup_cons] at hnod; tauto
  have hcases : (h = u ∧ b = v) ∨ (h = v ∧ b = u) := by
    rcases (show h = u ∨ h = v by simpa only [mem_insert, mem_singleton] using hh)
      with H | H
    · exact Or.inl ⟨H, by simp [b, H]⟩
    · exact Or.inr ⟨H, by simp [b, H, Ne.symm huv]⟩
  have hhb : h ≠ b := by
    rcases hcases with ⟨H, J⟩ | ⟨H, J⟩ <;> simp [H, J, huv, Ne.symm huv]
  have hhc : h ≠ c := by
    rcases hcases with ⟨H, _⟩ | ⟨H, _⟩ <;> simp [H, huc, hvc]
  have hbc : b ≠ c := by
    rcases hcases with ⟨_, H⟩ | ⟨_, H⟩ <;> simp [H, huc, hvc]
  have hhU : h ∈ U := by
    rcases hcases with ⟨H, _⟩ | ⟨H, _⟩ <;> simp [U, H]
  have hbU : b ∈ U := by
    rcases hcases with ⟨_, H⟩ | ⟨_, H⟩ <;> simp [U, H]
  have hcU : c ∈ U := by simp [U]
  have hvU : v ∈ U := by simp [U]
  have hUT (w : Fin G.n) (hw : w ∈ U) : w ∈ T := by
    simp only [U, mem_insert, mem_singleton] at hw
    rw [← hlist]
    rcases hw with H | H | H <;> simp [H]
  have hp : p ∈ R ∩ T := by rw [hRT]; simp
  have hq : q ∈ R ∩ T := by rw [hRT]; simp
  have hz : z ∈ L ∩ T := by rw [hLT]; simp
  have ht : t ∈ L ∩ T := by rw [hLT]; simp
  have hpR := (mem_inter.mp hp).1
  have hqR := (mem_inter.mp hq).1
  have hzL := (mem_inter.mp hz).1
  have htL := (mem_inter.mp ht).1
  have hCT (w x : Fin G.n) (hw : w ∈ U) (hx : x ∈ T) :
      x ∈ C w ↔ x = w := by
    have H : x ∈ C w ∩ T ↔ x ∈ C w := by simp [hx]
    rw [(hC w hw).1, mem_singleton] at H
    exact H.symm
  have noR (w : Fin G.n) (hw : w ∈ U) : w ∉ R := by
    intro H
    rcases hfR w H with J | J <;> rw [hfU w hw] at J <;> contradiction
  let paint := fun (e : Fin G.n → Fin 6) (w : Fin G.n) (i j : Fin 6) =>
    referenceSwitch e (fun x => x ∈ C w) i j
  let safe := fun (w : Fin G.n) (s : Fin 6) =>
    s = 0 ∨ s = 5 ∨ (s = 1 ∧ ¬ touch (C w) R) ∨ (s = 3 ∧ w = c)
  have paintAt (e : Fin G.n → Fin 6) (w x : Fin G.n) (i j : Fin 6)
      (hw : w ∈ U) (hx : x ∈ T) :
      paint e w i j x = if x = w then referenceFlip i j (e x) else e x := by
    simp only [paint, referenceSwitch, hCT w x hw hx]
  have paintOff (e : Fin G.n → Fin 6) (w x : Fin G.n) (i j : Fin 6)
      (hx : x ∉ C w) : paint e w i j x = e x := by
    simp [paint, referenceSwitch, hx]
  have paintRL (e : Fin G.n → Fin 6) (w x : Fin G.n) (i j : Fin 6)
      (hw : w ∈ U) (hx : x ∈ R ∪ L) : paint e w i j x = e x :=
    paintOff e w x i j (fun H => (mem_sdiff.mp ((hC w hw).2.1 H)).2 hx)
  have paintOK (e : Fin G.n → Fin 6) (w : Fin G.n) (i j : Fin 6)
      (hw : w ∈ U) (he : proper A e) (heRL : ∀ x ∈ R ∪ L, e x = f x)
      (hi : safe w i) (hj : safe w j) : proper A (paint e w i j) := by
    refine referenceSwitch_proper G (A ∪ T) e (fun x => x ∈ C w) i j he ?_
    intro x _ hx y hy hyw hxy
    have hyRL := (hC w hw).2.2 x hx y hy hyw hxy
    have H (s : Fin 6) (hs : safe w s) : e y ≠ s := by
      rw [heRL y hyRL]
      rcases mem_union.mp hyRL with hyR | hyL
      · rcases hs with S | S | ⟨S, hn⟩ | ⟨S, _⟩
        · rcases hfR y hyR with J | J <;> rw [S, J] <;> decide
        · rcases hfR y hyR with J | J <;> rw [S, J] <;> decide
        · exact (hn ⟨x, hx, y, hyR, hxy⟩).elim
        · rcases hfR y hyR with J | J <;> rw [S, J] <;> decide
      · rcases hs with S | S | ⟨S, _⟩ | ⟨S, W⟩
        · rcases hfL y hyL with J | J <;> rw [S, J] <;> decide
        · rcases hfL y hyL with J | J <;> rw [S, J] <;> decide
        · rcases hfL y hyL with J | J <;> rw [S, J] <;> decide
        · have Y : y = z := by
            by_contra hn
            exact hnoc ⟨x, W ▸ hx, y, mem_erase.mpr ⟨hn, hyL⟩, hxy⟩
          rw [Y, hfz, S]
          decide
    exact ⟨H i hi, H j hj⟩
  let d₀ := paint f b 0 5
  let d := paint d₀ c 0 5
  have d₀RL (x) (hx : x ∈ R ∪ L) : d₀ x = f x :=
    paintRL f b x 0 5 hbU hx
  have hd₀ : proper A d₀ :=
    paintOK f b 0 5 hbU hf (fun _ _ => rfl) (Or.inl rfl) (Or.inr (Or.inl rfl))
  have hd : proper A d :=
    paintOK d₀ c 0 5 hcU hd₀ d₀RL (Or.inl rfl) (Or.inr (Or.inl rfl))
  have dRL (x) (hx : x ∈ R ∪ L) : d x = f x :=
    (paintRL d₀ c x 0 5 hcU hx).trans (d₀RL x hx)
  have dkeep (x) (hxb : x ∉ C b) (hxc : x ∉ C c) : d x = f x :=
    (paintOff d₀ c x 0 5 hxc).trans (paintOff f b x 0 5 hxb)
  have dh : d h = 0 := by
    simp [d, d₀, paintAt, hcU, hbU, hUT h hhU, hhb, hhc, hfU h hhU]
  have db : d b = 5 := by
    simp [d, d₀, paintAt, hcU, hbU, hUT b hbU, hbc, hfU b hbU]
  have dc : d c = 5 := by
    simp [d, d₀, paintAt, hcU, hbU, hUT c hcU, Ne.symm hbc, hfU c hcU]
  have dp : d p = 1 := (dRL p (mem_union.mpr (Or.inl hpR))).trans hfp
  have dq : d q = 1 := (dRL q (mem_union.mpr (Or.inl hqR))).trans hfq
  have dz : d z = 2 := (dRL z (mem_union.mpr (Or.inr hzL))).trans hfz
  have dt : d t = 3 := (dRL t (mem_union.mpr (Or.inr htL))).trans hft
  have dv : d v = 0 ∨ d v = 5 := by
    rcases hcases with ⟨_, H⟩ | ⟨H, _⟩
    · exact Or.inr (by simpa only [H] using db)
    · exact Or.inl (by simpa only [H] using dh)
  have duv : ¬ (d u = 3 ∨ d u = d v) := by
    rcases hcases with ⟨H, J⟩ | ⟨H, J⟩
    · rw [← H, ← J, dh, db]
      decide
    · rw [← H, ← J, dh, db]
      decide
  have duk : d u = k u := by
    rw [hku]
    rcases hcases with ⟨H, J⟩ | ⟨H, J⟩
    · rw [ite_eq_left H]
      simpa only [H] using dh
    · have H' : h ≠ u := by simpa only [H] using Ne.symm huv
      rw [ite_eq_right H']
      simpa only [J] using db
  have hnon : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2.1
    | exact hcrit.not_colorable
    | exact hcrit.noncolorable
    | unfold SevenColour.CriticalAt at hcrit; aesop
  have glue (e o : Fin G.n → Fin 6) (he : proper A e) (ho : proper B o)
      (hm : ∀ x ∈ T, e x = o x) : False := by
    have hA (x) (hx : x ∉ B) : x ∈ A ∪ T := by
      by_cases H : x ∈ A
      · exact mem_union.mpr (Or.inl H)
      · exact mem_union.mpr (Or.inr ((hT x).2 ⟨H, hx⟩))
    have hB (x) (hx : x ∉ A) : x ∈ B ∪ T := by
      by_cases H : x ∈ B
      · exact mem_union.mpr (Or.inl H)
      · exact mem_union.mpr (Or.inr ((hT x).2 ⟨hx, H⟩))
    apply hnon
    refine PaperFour.Glue.partition_glue G 6 A B e o hsep
      (fun x hx y hy => he x (hA x hx) y (hA y hy))
      (fun x hx y hy => ho x (hB x hx) y (hB y hy)) ?_
    intro x hx hx' y hy hy'
    rw [hm x ((hT x).2 ⟨hx, hx'⟩), hm y ((hT y).2 ⟨hy, hy'⟩)]
  let good := fun (i j : Fin 6) (x : Fin G.n) =>
    x ∈ A ∪ T ∧ x ∉ R ∧ x ∉ C c ∧ (d x = i ∨ d x = j)
  let test := fun (e : Fin G.n → Fin 6) (a : Fin G.n) (i j : Fin 6) =>
    referenceSwitch e (fun x => Within G.graph (good i j) a x) i j
  have testOn (e) (a x) (i j) (H : Within G.graph (good i j) a x) :
      test e a i j x = referenceFlip i j (e x) := by simp [test, referenceSwitch, H]
  have testOff (e) (a x) (i j) (H : ¬ Within G.graph (good i j) a x) :
      test e a i j x = e x := by simp [test, referenceSwitch, H]
  have testR (e) (a x) (i j) (H : x ∈ R) : test e a i j x = e x :=
    testOff e a x i j (fun P => P.finish.2.1 H)
  have testC (e) (a x) (i j) (H : x ∈ C c) : test e a i j x = e x :=
    testOff e a x i j (fun P => P.finish.2.2.1 H)
  have testOK (e : Fin G.n → Fin 6) (a : Fin G.n) (i j : Fin 6)
      (he : proper A e) (heR : ∀ x ∈ R, e x = f x)
      (hpair : ∀ x, x ∉ C c → ((e x = i ∨ e x = j) ↔ (d x = i ∨ d x = j)))
      (hi : i ≠ 1 ∧ i ≠ 4) (hj : j ≠ 1 ∧ j ≠ 4)
      (hgate : ¬ Within G.graph (good i j) a z) : proper A (test e a i j) := by
    refine referenceSwitch_proper G (A ∪ T) e
      (fun x => Within G.graph (good i j) a x) i j he ?_
    intro x hx P y hy hny hxy
    have H : ¬ (e y = i ∨ e y = j) := by
      intro H
      have hyR : y ∉ R := by
        intro Y
        rw [heR y Y] at H
        rcases H with H | H
        · rcases hfR y Y with J | J
          · exact hi.1 (H.symm.trans J)
          · exact hi.2 (H.symm.trans J)
        · rcases hfR y Y with J | J
          · exact hj.1 (H.symm.trans J)
          · exact hj.2 (H.symm.trans J)
      have hyC : y ∉ C c := by
        intro Y
        have hxL : x ∈ L := by
          rcases mem_union.mp ((hC c hcU).2.2 y Y x hx P.finish.2.2.1 hxy.symm)
            with X | X
          · exact (P.finish.2.1 X).elim
          · exact X
        have hxz : x = z := by
          by_contra Hxz
          exact hnoc ⟨y, Y, x, mem_erase.mpr ⟨Hxz, hxL⟩, hxy.symm⟩
        exact hgate (hxz ▸ P)
      exact hny (.step P hxy ⟨hy, hyR, hyC, (hpair y hyC).mp H⟩)
    exact ⟨fun E => H (Or.inl E), fun E => H (Or.inr E)⟩
  have hcin : c ∈ C c := (hCT c c hcU (hUT c hcU)).2 rfl
  have hgpath : Within G.graph (good 2 0) z h := by
    by_contra H
    have H' : ¬ Within G.graph (good 2 0) h z := fun P => H P.reverse
    have hsb : safe b (g b) := by
      rcases hgb with E | E
      · exact Or.inr (Or.inr (Or.inl ⟨E, hgbR E⟩))
      · exact Or.inr (Or.inl E)
    have hsc : safe c (g c) := by
      simp only [mem_insert, mem_singleton] at hgc
      rcases hgc with E | E | E | E
      · exact Or.inl E
      · exact Or.inr (Or.inr (Or.inl ⟨E, hgcR (Or.inl E)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨E, rfl⟩))
      · exact Or.inr (Or.inl E)
    let eb := paint d b 5 (g b)
    let eg := paint eb c 5 (g c)
    have ebRL (x) (hx : x ∈ R ∪ L) : eb x = d x := paintRL d b x 5 (g b) hbU hx
    have egRL (x) (hx : x ∈ R ∪ L) : eg x = d x :=
      (paintRL eb c x 5 (g c) hcU hx).trans (ebRL x hx)
    have heg : proper A eg :=
      paintOK eb c 5 (g c) hcU
        (paintOK d b 5 (g b) hbU hd dRL (Or.inr (Or.inl rfl)) hsb)
        (fun x hx => (ebRL x hx).trans (dRL x hx)) (Or.inr (Or.inl rfl)) hsc
    have egPair (x) (hx : x ∉ C c) : (eg x = 2 ∨ eg x = 0) ↔ d x = 2 ∨ d x = 0 := by
      rw [show eg x = eb x from paintOff eb c x 5 (g c) hx]
      by_cases J : x ∈ C b
      · simpa only [eb, paint, referenceSwitch, ite_eq_left J] using
          referenceFlip_g_pair (g b) (d x) hgb
      · rw [show eb x = d x from paintOff d b x 5 (g b) J]
    have egH : eg h = d h := by
      simp [eg, eb, paintAt, hcU, hbU, hUT h hhU, hhb, hhc]
    have egB : eg b = g b := by
      simp [eg, eb, paintAt, hcU, hbU, hUT b hbU, hbc, db]
    have egC : eg c = g c := by
      simp [eg, eb, paintAt, hcU, hbU, hUT c hcU, Ne.symm hbc, dc]
    have hH : good 2 0 h :=
      ⟨mem_union.mpr (Or.inr (hUT h hhU)), noR h hhU,
        fun J => hhc ((hCT c h hcU (hUT h hhU)).mp J), Or.inr dh⟩
    let E := test eg h 2 0
    have hE : proper A E :=
      testOK eg h 2 0 heg (fun x hx => (egRL x (mem_union.mpr (Or.inl hx))).trans
        (dRL x (mem_union.mpr (Or.inl hx)))) egPair (by decide) (by decide) H'
    have mp : E p = g p := by
      change test eg h 2 0 p = g p
      rw [testR eg h p 2 0 hpR, egRL p (mem_union.mpr (Or.inl hpR)), dp, hgp]
    have mq : E q = g q := by
      change test eg h 2 0 q = g q
      rw [testR eg h q 2 0 hqR, egRL q (mem_union.mpr (Or.inl hqR)), dq, hgq]
    have mz : E z = g z := by
      change test eg h 2 0 z = g z
      rw [testOff eg h z 2 0 H', egRL z (mem_union.mpr (Or.inr hzL)), dz, hgz]
    have mt : E t = g t := by
      have J : ¬ Within G.graph (good 2 0) h t := by
        intro Q
        have K : d t = 2 ∨ d t = 0 := Q.finish.2.2.2
        rw [dt] at K
        exact (by decide : ¬ ((3 : Fin 6) = 2 ∨ (3 : Fin 6) = 0)) K
      change test eg h 2 0 t = g t
      rw [testOff eg h t 2 0 J, egRL t (mem_union.mpr (Or.inr htL)), dt, hgt]
    have mh : E h = g h := by
      change test eg h 2 0 h = g h
      rw [testOn eg h h 2 0 (.refl hH), egH, dh, referenceFlip_right, hgh]
    have mb : E b = g b := by
      have J : ¬ Within G.graph (good 2 0) h b := by
        intro Q
        have K : d b = 2 ∨ d b = 0 := Q.finish.2.2.2
        rw [db] at K
        exact (by decide : ¬ ((5 : Fin 6) = 2 ∨ (5 : Fin 6) = 0)) K
      change test eg h 2 0 b = g b
      rw [testOff eg h b 2 0 J, egB]
    have mc : E c = g c := by
      change test eg h 2 0 c = g c
      rw [testC eg h c 2 0 hcin, egC]
    have muv : E u = g u ∧ E v = g v := by
      rcases hcases with ⟨J, K⟩ | ⟨J, K⟩
      · exact ⟨by simpa only [J] using mh, by simpa only [K] using mb⟩
      · exact ⟨by simpa only [K] using mb, by simpa only [J] using mh⟩
    refine glue E g hE hg ?_
    intro x hx
    rw [← hlist] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with J | J | J | J | J | J | J
    · rw [J]; exact mp
    · rw [J]; exact mq
    · rw [J]; exact mz
    · rw [J]; exact mt
    · rw [J]; exact muv.1
    · rw [J]; exact muv.2
    · rw [J]; exact mc
  have hkpath : Within G.graph (good 3 (d v)) t v := by
    by_contra H
    have H' : ¬ Within G.graph (good 3 (d v)) v t := fun P => H P.reverse
    have hsc : safe c (k c) := by
      simp only [mem_insert, mem_singleton] at hkc
      rcases hkc with E | E | E
      · exact Or.inl E
      · exact Or.inr (Or.inr (Or.inl ⟨E, hgcR (Or.inr E)⟩))
      · exact Or.inr (Or.inl E)
    let ek := paint d c 5 (k c)
    have ekRL (x) (hx : x ∈ R ∪ L) : ek x = d x := paintRL d c x 5 (k c) hcU hx
    have hek : proper A ek :=
      paintOK d c 5 (k c) hcU hd dRL (Or.inr (Or.inl rfl)) hsc
    have ekT (x) (hx : x ∈ T) (J : x ≠ c) : ek x = d x := by
      rw [show ek x = _ from paintAt d c x 5 (k c) hcU hx, ite_eq_right J]
    have ekC : ek c = k c := by
      simp [ek, paintAt, hcU, hUT c hcU, dc]
    have hgate : ¬ Within G.graph (good 3 (d v)) v z := by
      intro P
      have K : d z = 3 ∨ d z = d v := P.finish.2.2.2
      rw [dz] at K
      rcases dv with J | J
      · rw [J] at K
        exact (by decide : ¬ ((2 : Fin 6) = 3 ∨ (2 : Fin 6) = 0)) K
      · rw [J] at K
        exact (by decide : ¬ ((2 : Fin 6) = 3 ∨ (2 : Fin 6) = 5)) K
    have hvGood : good 3 (d v) v :=
      ⟨mem_union.mpr (Or.inr (hUT v hvU)), noR v hvU,
        fun J => hvc ((hCT c v hcU (hUT v hvU)).mp J), Or.inr rfl⟩
    have hvcol : d v ≠ 1 ∧ d v ≠ 4 := by
      rcases dv with J | J <;> rw [J] <;> decide
    let E := test ek v 3 (d v)
    have hE : proper A E := testOK ek v 3 (d v) hek
      (fun x hx => (ekRL x (mem_union.mpr (Or.inl hx))).trans
        (dRL x (mem_union.mpr (Or.inl hx))))
      (fun x hx => by rw [show ek x = d x from paintOff d c x 5 (k c) hx])
      (by decide) hvcol hgate
    have mp : E p = k p := by
      change test ek v 3 (d v) p = k p
      rw [testR ek v p 3 (d v) hpR, ekRL p (mem_union.mpr (Or.inl hpR)), dp, hkp]
    have mq : E q = k q := by
      change test ek v 3 (d v) q = k q
      rw [testR ek v q 3 (d v) hqR, ekRL q (mem_union.mpr (Or.inl hqR)), dq, hkq]
    have mz : E z = k z := by
      change test ek v 3 (d v) z = k z
      rw [testOff ek v z 3 (d v) hgate, ekRL z (mem_union.mpr (Or.inr hzL)), dz, hkz]
    have mt : E t = k t := by
      change test ek v 3 (d v) t = k t
      rw [testOff ek v t 3 (d v) H', ekRL t (mem_union.mpr (Or.inr htL)), dt, hkt]
    have mu : E u = k u := by
      change test ek v 3 (d v) u = k u
      rw [testOff ek v u 3 (d v) (fun P => duv P.finish.2.2.2),
        ekT u (hUT u (by simp [U])) huc, duk]
    have mv : E v = k v := by
      change test ek v 3 (d v) v = k v
      rw [testOn ek v v 3 (d v) (.refl hvGood), ekT v (hUT v hvU) hvc,
        referenceFlip_right, hkv]
    have mc : E c = k c := by
      change test ek v 3 (d v) c = k c
      rw [testC ek v c 3 (d v) hcin, ekC]
    refine glue E k hE hk ?_
    intro x hx
    rw [← hlist] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with J | J | J | J | J | J | J
    · rw [J]; exact mp
    · rw [J]; exact mq
    · rw [J]; exact mz
    · rw [J]; exact mt
    · rw [J]; exact mu
    · rw [J]; exact mv
    · rw [J]; exact mc
  exact ⟨d, hd, dkeep, dh, db, dc, hgpath, hkpath⟩

end PaperFour.TransferReferencePaths

#print axioms PaperFour.TransferReferencePaths.transfer_reference_paths
