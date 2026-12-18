import PaperFour.StarWithin
import PaperFour.ModelToRooted
import PaperFour.FirstExit

namespace PaperFour.FiveRootForestPacking
open C21 C21.Graph Finset
open scoped Classical
private structure FiveRootStage (G : Graph) (H : Finset (Fin G.n))
    (t : Fin 5 → Fin G.n) (f : Fin G.n → Fin 6) (p : Fin 5 → Option (Fin 5))
    (m : ℕ) (B : Fin 5 → Fin G.n → Prop) : Prop where
  root : ∀ i, B i (t i)
  support : ∀ i x, B i x → x ∈ H ∧
    (f x = f (t i) ∨ ∃ j, m ≤ j.val ∧ p j = some i ∧ f x = f (t j))
  sep : ∀ i j, i ≠ j → ∀ x, B i x → ¬ B j x
  conn : ∀ i x y, B i x → B i y → Within G.graph (B i) x y
  contact : ∀ i j, m ≤ j.val → p j = some i →
    ∃ x, B i x ∧ ∃ y, B j y ∧ G.graph.Adj x y

private theorem fiveRoot_within_reachable {G : Graph} {P : Fin G.n → Prop}
    {r x : Fin G.n} (w : Within G.graph P r x) :
    Within G.graph (fun y => Within G.graph P r y) r x := by
  induction w with
  | refl hr => exact .refl (.refl hr)
  | step q e hz ih => exact .step ih e (.step q e hz)

private theorem fiveRoot_stage_step (G : Graph) (H : Finset (Fin G.n))
    (t : Fin 5 → Fin G.n) (f : Fin G.n → Fin 6) (p : Fin 5 → Option (Fin 5))
    (hf : Function.Injective (fun i => f (t i)))
    (hord : ∀ i j, p j = some i → i < j)
    (hpaths : ∀ i j, p j = some i →
      Within G.graph (fun x => x ∈ H ∧ (f x = f (t i) ∨ f x = f (t j)))
        (t i) (t j))
    (j : Fin 5) (B : Fin 5 → Fin G.n → Prop)
    (h : FiveRootStage G H t f p (j.val + 1) B) :
    ∃ C, FiveRootStage G H t f p j.val C := by
  have hs : ∀ k x, B k x → x ∈ H ∧
      (f x = f (t k) ∨ ∃ l, j.val ≤ l.val ∧ p l = some k ∧ f x = f (t l)) := by
    intro k x hx
    obtain ⟨hH, hc⟩ := h.support k x hx
    refine ⟨hH, ?_⟩
    rcases hc with hc | ⟨l, hl, hp, hc⟩
    · exact Or.inl hc
    · exact Or.inr ⟨l, by omega, hp, hc⟩
  cases hp : p j with
  | none =>
    refine ⟨B, ⟨h.root, hs, h.sep, h.conn, ?_⟩⟩
    intro a k hk hpk
    by_cases e : k = j
    · rw [e, hp] at hpk
      simp at hpk
    · have hn : k.val ≠ j.val := fun eq => e (Fin.ext eq)
      exact h.contact a k (by omega) hpk
  | some i =>
    have hi : i.val < j.val := hord i j hp
    have hij : i ≠ j := by
      intro e
      rw [e] at hi
      exact (Nat.lt_irrefl _) hi
    have onlyColor : ∀ a : Fin 5, a.val < j.val + 1 →
        ∀ k x, B k x → f x = f (t a) → k = a := by
      intro a ha k x hx hc
      rcases (h.support k x hx).2 with eq | ⟨l, hl, _, eq⟩
      · exact hf (eq.symm.trans hc)
      · have el : l = a := hf (eq.symm.trans hc)
        rw [el] at hl
        omega
    let P : Fin G.n → Prop := fun x =>
      B i x ∨ (x ∈ H ∧ (f x = f (t i) ∨ f x = f (t j)) ∧
        ∀ k, k ≠ i → ¬ B k x)
    let C : Fin 5 → Fin G.n → Prop := fun k x =>
      if k = i then Within G.graph P (t i) x else B k x
    have center (x : Fin G.n) : C i x ↔ Within G.graph P (t i) x := by
      simp [C]
    have other (k : Fin 5) (hk : k ≠ i) (x : Fin G.n) : C k x ↔ B k x := by
      simp [C, hk]
    have grow : ∀ k x, B k x → C k x := by
      intro k x hx
      by_cases ek : k = i
      · subst k
        exact (center x).mpr ((h.conn i (t i) x (h.root i) hx).mono
          (fun _ hy => Or.inl hy))
      · exact (other k ek x).mpr hx
    have avoid : ∀ k, k ≠ i → ∀ x, C i x → ¬ B k x := by
      intro k hk x hx hy
      rcases ((center x).mp hx).finish with hb | ⟨_, _, hh⟩
      · exact h.sep i k (Ne.symm hk) x hb hy
      · exact hh k hk hy
    have follow : ∀ {x y}, Within G.graph
        (fun z => z ∈ H ∧ (f z = f (t i) ∨ f z = f (t j))) x y →
        C i x → C i y ∨ ∃ a, C i a ∧ ∃ b, C j b ∧ G.graph.Adj a b := by
      intro x y w
      induction w with
      | refl _ =>
        intro hx
        exact Or.inl hx
      | @step y z q e hz ih =>
        intro hx
        rcases ih hx with hy | hc
        · by_cases hbj : B j z
          · exact Or.inr ⟨y, hy, z, grow j z hbj, e⟩
          · have hzP : P z := by
              refine Or.inr ⟨hz.1, hz.2, ?_⟩
              intro k hk hb
              rcases hz.2 with hci | hcj
              · exact hk (onlyColor i (by omega) k z hb hci)
              · have ek : k = j := onlyColor j (by omega) k z hb hcj
                rw [ek] at hb
                exact hbj hb
            exact Or.inl ((center z).mpr (.step ((center y).mp hy) e hzP))
        · exact Or.inr hc
    have link : ∃ a, C i a ∧ ∃ b, C j b ∧ G.graph.Adj a b := by
      rcases follow (hpaths i j hp) (grow i (t i) (h.root i)) with hj | hc
      · exact (avoid j (Ne.symm hij) (t j) hj (h.root j)).elim
      · exact hc
    refine ⟨C, ⟨fun k => grow k (t k) (h.root k), ?_, ?_, ?_, ?_⟩⟩
    · intro k x hx
      by_cases ek : k = i
      · subst k
        rcases ((center x).mp hx).finish with hxB | ⟨hxH, hc, _⟩
        · exact hs i x hxB
        · rcases hc with hc | hc
          · exact ⟨hxH, Or.inl hc⟩
          · exact ⟨hxH, Or.inr ⟨j, le_rfl, hp, hc⟩⟩
      · exact hs k x ((other k ek x).mp hx)
    · intro a b hab x hx hy
      by_cases ea : a = i
      · subst a
        exact avoid b (Ne.symm hab) x hx ((other b (Ne.symm hab) x).mp hy)
      · by_cases eb : b = i
        · subst b
          exact avoid a ea x hy ((other a ea x).mp hx)
        · exact h.sep a b hab x ((other a ea x).mp hx) ((other b eb x).mp hy)
    · intro k x y hx hy
      by_cases ek : k = i
      · subst k
        have lift (z : Fin G.n) (hz : C i z) : Within G.graph (C i) (t i) z :=
          (fiveRoot_within_reachable ((center z).mp hz)).mono
            (fun v hv => (center v).mpr hv)
        exact (lift x hx).reverse.trans (lift y hy)
      · exact (h.conn k x y ((other k ek x).mp hx) ((other k ek y).mp hy)).mono
          (fun v hv => (other k ek v).mpr hv)
    · intro a k hk hpk
      by_cases ek : k = j
      · subst k
        have ea : a = i := Option.some.inj (hpk.symm.trans hp)
        subst a
        exact link
      · have hn : k.val ≠ j.val := fun eq => ek (Fin.ext eq)
        obtain ⟨x, hx, y, hy, e⟩ := h.contact a k (by omega) hpk
        exact ⟨x, grow a x hx, y, grow k y hy, e⟩
theorem five_root_forest_packing : ∀ (G : Graph) (H : Finset (Fin G.n)) (t : Fin 5 → Fin G.n) (f : Fin G.n → Fin 6) (p : Fin 5 → Option (Fin 5)), Function.Injective t → (∀ i, t i ∈ H) → Function.Injective (fun i => f (t i)) → (∀ i j, p j = some i → i < j) → (∀ i j, i < j → ¬ G.graph.Adj (t i) (t j) → p j = some i) → (∀ i j, p j = some i → Within G.graph (fun x => x ∈ H ∧ (f x = f (t i) ∨ f x = f (t j))) (t i) (t j)) → ∃ M : C21.Model (⊤ : SimpleGraph (Fin 5)) G.graph, (∀ i, M.bag i (t i)) ∧ (∀ i x, M.bag i x → x ∈ H) := by
  intro G H t f p ht hH hf hord hmissing hpaths
  have build : ∀ d : ℕ, d ≤ 5 → ∃ B, FiveRootStage G H t f p (5 - d) B := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun i x => x = t i, ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
      · intro i x hx
        change x = t i at hx
        rw [hx]
        exact ⟨hH i, Or.inl rfl⟩
      · intro i j hij x hx hy
        exact hij (ht (hx.symm.trans hy))
      · intro i x y hx hy
        change x = t i at hx
        change y = t i at hy
        rw [hy.trans hx.symm]
        exact .refl hx
      · intro i j hj _
        have hj' := j.isLt
        omega
    | succ d ih =>
      intro hd
      obtain ⟨B, hB⟩ := ih (by omega)
      let j : Fin 5 := ⟨5 - (d + 1), by omega⟩
      have eq : j.val + 1 = 5 - d := by
        change 5 - (d + 1) + 1 = 5 - d
        omega
      apply fiveRoot_stage_step G H t f p hf hord hpaths j B
      rw [eq]
      exact hB
  obtain ⟨B, hB⟩ := build 5 le_rfl
  have hnonempty (i : Fin 5) : ∃ x, B i x := ⟨t i, hB.root i⟩
  have hsep := hB.sep
  have hconn := hB.conn
  have heq (i j : Fin 5) (x : Fin G.n) (hi : B i x) (hj : B j x) : i = j :=
    Classical.byContradiction (fun hn => hsep i j hn x hi hj)
  have hdisj (i j : Fin 5) (hij : i ≠ j) : Disjoint {x | B i x} {x | B j x} := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hsep i j hij x hx hy
  have forward : ∀ i j : Fin 5, i < j →
      ∃ x, B i x ∧ ∃ y, B j y ∧ G.graph.Adj x y := by
    intro i j hij
    by_cases e : G.graph.Adj (t i) (t j)
    · exact ⟨t i, hB.root i, t j, hB.root j, e⟩
    · exact hB.contact i j (Nat.zero_le _) (hmissing i j hij e)
  have htop (i j : Fin 5) (e : (⊤ : SimpleGraph (Fin 5)).Adj i j) :
      ∃ x, B i x ∧ ∃ y, B j y ∧ G.graph.Adj x y := by
    rcases lt_or_gt_of_ne e.ne with hlt | hgt
    · exact forward i j hlt
    · obtain ⟨y, hy, x, hx, hadj⟩ := forward j i hgt
      exact ⟨x, hx, y, hy, hadj.symm⟩
  have htop' (i j : Fin 5) (e : (⊤ : SimpleGraph (Fin 5)).Adj i j) :
      ∃ x y, B i x ∧ B j y ∧ G.graph.Adj x y := by
    obtain ⟨x, hx, y, hy, hadj⟩ := htop i j e
    exact ⟨x, y, hx, hy, hadj⟩
  let M : C21.Model (⊤ : SimpleGraph (Fin 5)) G.graph := by
    first
    | refine { bag := B, .. }
    | refine ⟨B, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | exact hnonempty
      | exact hconn
      | exact hsep
      | exact hdisj
      | exact htop
      | exact htop'
      | intro i; exact ⟨⟨t i, hB.root i⟩⟩
      | intros; solve_by_elim
      | intro i j e
        obtain ⟨x, hx, y, hy, hadj⟩ := htop i j e
        aesop
      | intros; aesop
  refine ⟨M, ?_, ?_⟩
  · intro i
    change B i (t i)
    exact hB.root i
  · intro i x hx
    change B i x at hx
    exact (hB.support i x hx).1

end PaperFour.FiveRootForestPacking

#print axioms PaperFour.FiveRootForestPacking.five_root_forest_packing
