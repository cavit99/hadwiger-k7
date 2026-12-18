import PaperFour.CElevenReducedRequestPalette
import PaperFour.FiveRootForestPacking
import PaperFour.RootSupport
import PaperFour.RootSingletons
import PaperFour.ModelToRooted

namespace PaperFour.CElevenMiddleForestCompletion
open C21 C21.Graph Finset
open scoped Classical
private theorem middle_extend_path {V : Type*} [Fintype V]
    (L : SimpleGraph V) (P D C : Finset V) (s r : V)
    (hs : s ∈ P) (hsD : s ∉ D) (hrD : r ∈ D)
    (hCD : ∀ x ∈ P, x ∈ D → x ∈ C)
    (hp : Within L (fun x => x ∈ P) s r) :
    ∃ B : Finset V, s ∈ B ∧ B ⊆ P ∧ Disjoint B D ∧
      (∀ x ∈ B, ∀ y ∈ B, Within L (fun z => z ∈ B) x y) ∧
      ∃ x ∈ C, ∃ y ∈ B, L.Adj x y := by
  classical
  let W := fun x => x ∈ P ∧ x ∉ D
  let B := Finset.univ.filter (fun x => Within L W s x)
  have hB : ∀ x, x ∈ B ↔ Within L W s x := by
    intro x
    simp [B]
  have hreach : ∀ {x}, Within L W s x → Within L (fun z => z ∈ B) s x := by
    intro x p
    induction p with
    | refl h => exact .refl ((hB _).2 (.refl h))
    | step q adj hz ih => exact .step ih adj ((hB _).2 (.step q adj hz))
  have hcross : ∀ {z}, Within L (fun x => x ∈ P) s z →
      Within L W s z ∨ ∃ x ∈ C, ∃ y ∈ B, L.Adj x y := by
    intro z p
    induction p with
    | refl => exact Or.inl (.refl ⟨hs, hsD⟩)
    | @step y z q adj hz ih =>
      rcases ih with h | h
      · by_cases hd : z ∈ D
        · exact Or.inr ⟨z, hCD z hz hd, y, (hB y).2 h, adj.symm⟩
        · exact Or.inl (.step h adj ⟨hz, hd⟩)
      · exact Or.inr h
  refine ⟨B, (hB s).2 (.refl ⟨hs, hsD⟩), ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ((hB x).1 hx).finish.1
  · apply Finset.disjoint_left.mpr
    intro x hx hd
    exact ((hB x).1 hx).finish.2 hd
  · intro x hx y hy
    exact (hreach ((hB x).1 hx)).reverse.trans (hreach ((hB y).1 hy))
  · rcases hcross hp with h | h
    · exact (h.finish.2 hrD).elim
    · exact h
private theorem middle_pack_path {V : Type*} [Fintype V]
    (L : SimpleGraph V) (U : Finset V) (s : Fin 5 → V) (c : V → Fin 5)
    (hs : ∀ i, s i ∈ U ∧ c (s i) = i)
    (hp : ∀ i j : Fin 5, i.val + 1 = j.val →
      Within L (fun x => x ∈ U ∧ (c x = i ∨ c x = j)) (s i) (s j)) :
    ∃ B : Fin 5 → Finset V,
      (∀ i, s i ∈ B i ∧ B i ⊆ U) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within L (fun z => z ∈ B i) x y) ∧
      (∀ i j : Fin 5, i.val + 1 = j.val → ∃ x ∈ B i, ∃ y ∈ B j, L.Adj x y) := by
  classical
  have stage : ∀ n : ℕ, n + 1 ≤ 5 → ∃ B : Fin 5 → Finset V,
      (∀ i : Fin 5, i.val < n + 1 →
        s i ∈ B i ∧ ∀ x ∈ B i, x ∈ U ∧ (c x = i ∨ (c x).val + 1 = i.val)) ∧
      (∀ i j : Fin 5, i.val < n + 1 → j.val < n + 1 → i ≠ j →
        Disjoint (B i) (B j)) ∧
      (∀ i : Fin 5, i.val < n + 1 → ∀ x ∈ B i, ∀ y ∈ B i,
        Within L (fun z => z ∈ B i) x y) ∧
      (∀ i j : Fin 5, j.val < n + 1 → i.val + 1 = j.val →
        ∃ x ∈ B i, ∃ y ∈ B j, L.Adj x y) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun i => {s i}, ?_, ?_, ?_, ?_⟩
      · intro i _
        refine ⟨by simp, ?_⟩
        intro x hx
        have hxs : x = s i := Finset.mem_singleton.mp hx
        rw [hxs]
        exact ⟨(hs i).1, Or.inl (hs i).2⟩
      · intro i j hi hj hij
        exfalso
        apply hij
        apply Fin.ext
        omega
      · intro i _ x hx y hy
        have hxy : x = y :=
          (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
        rw [hxy]
        exact .refl hy
      · intro i j hj hij
        omega
    | succ n ih =>
      intro hn
      obtain ⟨B, hB, hdis, hconn, hlink⟩ := ih (by omega)
      let a : Fin 5 := ⟨n, by omega⟩
      let b : Fin 5 := ⟨n + 1, by omega⟩
      have ha : a.val = n := rfl
      have hb : b.val = n + 1 := rfl
      have haold : a.val < n + 1 := by omega
      have hab : a ≠ b := by
        intro h
        have hv := congrArg (fun i : Fin 5 => i.val) h
        omega
      let P := U.filter (fun x => c x = a ∨ c x = b)
      let D := Finset.univ.filter (fun x => ∃ i : Fin 5, i.val < n + 1 ∧ x ∈ B i)
      have hP : ∀ x, x ∈ P ↔ x ∈ U ∧ (c x = a ∨ c x = b) := by
        intro x
        simp [P]
      have hD : ∀ x, x ∈ D ↔ ∃ i : Fin 5, i.val < n + 1 ∧ x ∈ B i := by
        intro x
        simp [D]
      have hprev : ∀ i : Fin 5, i.val < n + 1 → ∀ x ∈ B i, (c x).val ≤ i.val := by
        intro i hi x hx
        rcases ((hB i hi).2 x hx).2 with h | h
        · exact le_of_eq (congrArg (fun j : Fin 5 => j.val) h)
        · omega
      have hsD : s b ∉ D := by
        intro h
        obtain ⟨i, hi, hsi⟩ := (hD _).1 h
        have hc := hprev i hi (s b) hsi
        rw [(hs b).2, hb] at hc
        omega
      have hCD : ∀ x ∈ P, x ∈ D → x ∈ B a := by
        intro x hx hd
        obtain ⟨i, hi, hxi⟩ := (hD x).1 hd
        have hupper := hprev i hi x hxi
        have hlower : n ≤ (c x).val := by
          rcases ((hP x).1 hx).2 with h | h
          · rw [h, ha] <;> omega
          · rw [h, hb] <;> omega
        have hia : i = a := Fin.ext (by omega)
        rwa [hia] at hxi
      have hpath : Within L (fun x => x ∈ P) (s b) (s a) :=
        (hp a b (by omega)).reverse.mono (fun x hx => (hP x).2 hx)
      obtain ⟨N, hsN, hNP, hND, hNc, hNl⟩ :=
        middle_extend_path L P D (B a) (s b) (s a)
          ((hP _).2 ⟨(hs b).1, Or.inr (hs b).2⟩) hsD
          ((hD _).2 ⟨a, haold, (hB a haold).1⟩) hCD hpath
      have hNd : ∀ i : Fin 5, i.val < n + 1 → Disjoint N (B i) := by
        intro i hi
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact Finset.disjoint_left.mp hND hx ((hD x).2 ⟨i, hi, hy⟩)
      have hold : ∀ i : Fin 5, i.val < n.succ + 1 → i ≠ b → i.val < n + 1 := by
        intro i hi hib
        by_contra h
        exact hib (Fin.ext (by omega))
      let Z := fun i : Fin 5 => if i = b then N else B i
      refine ⟨Z, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hib : i = b
        · subst i
          simp only [Z, if_pos rfl]
          refine ⟨hsN, ?_⟩
          intro x hx
          obtain ⟨hxU, hc | hc⟩ := (hP x).1 (hNP hx)
          · exact ⟨hxU, Or.inr (by rw [hc, ha, hb])⟩
          · exact ⟨hxU, Or.inl hc⟩
        · simpa only [Z, if_neg hib] using hB i (hold i hi hib)
      · intro i j hi hj hij
        by_cases hib : i = b
        · have hjb : j ≠ b := fun h => hij (hib.trans h.symm)
          simpa only [Z, if_pos hib, if_neg hjb] using hNd j (hold j hj hjb)
        · by_cases hjb : j = b
          · simpa only [Z, if_neg hib, if_pos hjb] using (hNd i (hold i hi hib)).symm
          · simpa only [Z, if_neg hib, if_neg hjb] using
              hdis i j (hold i hi hib) (hold j hj hjb) hij
      · intro i hi
        by_cases hib : i = b
        · simpa only [Z, if_pos hib] using hNc
        · simpa only [Z, if_neg hib] using hconn i (hold i hi hib)
      · intro i j hj hij
        by_cases hjb : j = b
        · have hjv : j.val = n + 1 := by rw [hjb, hb]
          have hia : i = a := Fin.ext (by omega)
          rw [hia, hjb]
          simpa only [Z, if_neg hab, if_pos rfl] using hNl
        · have hjold := hold j hj hjb
          have hiold : i.val < n + 1 := by omega
          have hib : i ≠ b := by
            intro h
            rw [h, hb] at hiold
            omega
          simpa only [Z, if_neg hib, if_neg hjb] using hlink i j hjold hij
  obtain ⟨B, hB, hd, hc, hl⟩ := stage 4 (by decide)
  refine ⟨B, ?_, fun i j => hd i j i.isLt j.isLt, fun i => hc i i.isLt,
    fun i j => hl i j j.isLt⟩
  intro i
  refine ⟨(hB i i.isLt).1, ?_⟩
  intro x hx
  exact ((hB i i.isLt).2 x hx).1
theorem celeven_middle_forest_completion : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (g : Fin G.n → Fin 6), Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → Disjoint A T → let E : Finset (Fin 7 × Fin 7) := {(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)}; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let q : Fin 7 × Fin 7 := (3,6); let proper := fun f : Fin G.n → Fin 6 => ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y; proper g → (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) = q)) → (∀ e p : Fin 7 × Fin 7, e ∈ E → p ∈ E → [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f : Fin G.n → Fin 6, proper f ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) = q ∨ (i,j) = e))) → ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ i j : Fin 7, i < j → i ∉ ({3,6} : Finset (Fin 7)) → j ∉ ({3,6} : Finset (Fin 7)) → (i,j) ≠ (0,1) → ¬ G.graph.Adj (t i) (t j) → ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y) := by
  classical
  intro G A T t g ht hT hAT E hE q proper hg hq hn
  have hqin : q ∈ ({(1,3),(3,6),(0,1)} : Finset (Fin 7 × Fin 7)) := by
    change (3,6) ∈ ({(1,3),(3,6),(0,1)} : Finset (Fin 7 × Fin 7))
    decide
  have hpal := CElevenReducedRequestPalette.celeven_reduced_request_palette
    G A T t q g ht hT hE hqin hg hq hn
  let r : Fin 5 → Fin 7 := fun a =>
    if q = (1,3) then [2,6,4,5,0].get a
    else if q = (3,6) then [0,4,2,5,1].get a else [4,5,6,2,3].get a
  let F : Finset (Fin 5 × Fin 5) :=
    if q = (3,6) then {(0,1),(1,2),(2,3),(3,4)}
    else {(0,2),(0,3),(1,2),(1,3),(2,4)}
  let U := (A ∪ T).filter (fun x => g x ≠ g (t q.1))
  change Function.Injective r ∧
    (∀ i : Fin 7, i ∉ ({3,6} : Finset (Fin 7)) ↔ ∃ a, r a = i) ∧
    (∀ a b : Fin 5, (a,b) ∈ F ∨ (b,a) ∈ F ↔
      a ≠ b ∧ ¬ G.graph.Adj (t (r a)) (t (r b)) ∧
        (q ≠ (3,6) ∨ ({r a,r b} : Finset (Fin 7)) ≠ {0,1})) ∧
    t 3 ∉ U ∧ t 6 ∉ U ∧
    ∃ c : Fin G.n → Fin 5,
      (∀ a, t (r a) ∈ U ∧ c (t (r a)) = a) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → c x ≠ c y) ∧
      ∀ e ∈ F, Within G.graph (fun z => z ∈ U ∧ (c z = e.1 ∨ c z = e.2))
        (t (r e.1)) (t (r e.2)) at hpal
  obtain ⟨hr, hcover, hmiss, h3, h6, c, hc, _, hpaths⟩ := hpal
  have hF : ∀ a b : Fin 5, (a,b) ∈ F ↔ a.val + 1 = b.val := by
    have hq' : q = (3,6) := rfl
    have hF' : F = ({(0,1),(1,2),(2,3),(3,4)} : Finset (Fin 5 × Fin 5)) := by
      simp only [F, if_pos hq']
    rw [hF']
    first
    | decide
    | intro a b
      fin_cases a <;> fin_cases b <;> decide
  obtain ⟨B, hB, hBd, hBc, hBl⟩ :=
    middle_pack_path G.graph U (fun a => t (r a)) c hc
      (fun a b hab => hpaths (a,b) ((hF a b).2 hab))
  let R := (Finset.univ : Finset (Fin 5)).image r
  have hR : ∀ i, i ∈ R ↔ ∃ a : Fin 5, r a = i := by
    intro i
    simp [R]
  have hU : U ⊆ A ∪ image t R := by
    intro x hx
    have hx' : x ∈ A ∪ T := (Finset.mem_filter.mp hx).1
    rcases Finset.mem_union.mp hx' with hxA | hxT
    · exact Finset.mem_union.mpr (Or.inl hxA)
    · obtain ⟨i, hi⟩ := (hT x).1 hxT
      have hi' : i ∉ ({3,6} : Finset (Fin 7)) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · apply h3
          rwa [← h, hi]
        · apply h6
          rwa [← h, hi]
      exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨i, (hR i).2 ((hcover i).1 hi'), hi⟩))
  let Y : Fin 7 → Finset (Fin G.n) := fun i =>
    if h : ∃ a : Fin 5, r a = i then B (Classical.choose h) else ∅
  have hY : ∀ a, Y (r a) = B a := by
    intro a
    have h : ∃ b : Fin 5, r b = r a := ⟨a, rfl⟩
    have hb : Classical.choose h = a := hr (Classical.choose_spec h)
    simp only [Y, dif_pos h, hb]
  have hYr : ∀ i ∈ R, t i ∈ Y i ∧ Y i ⊆ A ∪ image t R := by
    intro i hi
    obtain ⟨a, ha⟩ := (hR i).1 hi
    rw [← ha, hY a]
    refine ⟨(hB a).1, ?_⟩
    intro x hx
    exact hU ((hB a).2 hx)
  have hYd : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (Y i) (Y j) := by
    intro i hi j hj hij
    obtain ⟨a, ha⟩ := (hR i).1 hi
    obtain ⟨b, hb⟩ := (hR j).1 hj
    rw [← ha, ← hb, hY a, hY b]
    exact hBd a b (fun h => hij (ha.symm.trans ((congrArg r h).trans hb)))
  have htA : ∀ i, t i ∉ A := fun i hi =>
    Finset.disjoint_left.mp hAT hi ((hT _).2 ⟨i,rfl⟩)
  let X := fun i => if i ∈ R then Y i else {t i}
  obtain ⟨hXr, hXd⟩ := RootSingletons.root_singletons G t A R Y ht htA hYr hYd
  have hX : ∀ a, X (r a) = B a := by
    intro a
    have h : r a ∈ R := (hR _).2 ⟨a,rfl⟩
    simp only [X, if_pos h, hY]
  refine ⟨X, hXr, hXd, ?_, ?_⟩
  · intro i x hx y hy
    by_cases hi : i ∈ R
    · obtain ⟨a, ha⟩ := (hR i).1 hi
      have he : X i = B a := by rw [← ha, hX a]
      rw [he] at hx hy ⊢
      exact hBc a x hx y hy
    · have he : X i = {t i} := if_neg hi
      rw [he] at hx hy ⊢
      have hxy : x = y :=
        (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
      rw [hxy]
      exact .refl hy
  · intro i j hij hi hj h01 hnadj
    obtain ⟨a, ha⟩ := (hcover i).1 hi
    obtain ⟨b, hb⟩ := (hcover j).1 hj
    have hab : a ≠ b := fun h =>
      (ne_of_lt hij) (ha.symm.trans ((congrArg r h).trans hb))
    have hset : ({i,j} : Finset (Fin 7)) ≠ {0,1} := by
      intro h
      have hi' : i ∈ ({0,1} : Finset (Fin 7)) := by rw [← h]; simp
      have hj' : j ∈ ({0,1} : Finset (Fin 7)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi' hj'
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      exact h01 (by rw [hi0, hj1])
    have he := (hmiss a b).2
      ⟨hab, by simpa only [ha, hb] using hnadj,
        Or.inr (by simpa only [ha, hb] using hset)⟩
    have hai : X i = B a := by rw [← ha, hX a]
    have hbj : X j = B b := by rw [← hb, hX b]
    rw [hai, hbj]
    rcases he with h | h
    · exact hBl a b ((hF a b).1 h)
    · obtain ⟨y, hy, x, hx, hadj⟩ := hBl b a ((hF b a).1 h)
      exact ⟨x, hx, y, hy, hadj.symm⟩

end PaperFour.CElevenMiddleForestCompletion

#print axioms PaperFour.CElevenMiddleForestCompletion.celeven_middle_forest_completion
