import PaperFour.FirstExit
import PaperFour.StarWithin
import PaperFour.WalkNodup

namespace PaperFour.TransferDistinctArmContacts
open C21 C21.Graph Finset
open scoped Classical
private theorem transfer_walk_within (G : Graph) {x y : Fin G.n}
    (p : G.graph.Walk x y) :
    Within G.graph (fun a => a ∈ p.support.toFinset) x y := by
  induction p with
  | nil =>
      exact .refl (by simp [SimpleGraph.Walk.support])
  | @cons a b c e p ih =>
      have hsub (d : Fin G.n) (hd : d ∈ p.support.toFinset) :
          d ∈ (SimpleGraph.Walk.cons e p).support.toFinset := by
        simp only [List.mem_toFinset, SimpleGraph.Walk.support, List.mem_cons]
        exact Or.inr (List.mem_toFinset.mp hd)
      have ha : a ∈ (SimpleGraph.Walk.cons e p).support.toFinset := by
        simp [SimpleGraph.Walk.support]
      exact ((Within.refl ha).step e (hsub b ih.start)).trans (ih.mono hsub)

private theorem transfer_before_contact (G : Graph) (P : Fin G.n → Prop)
    (F : Finset (Fin G.n)) {x y : Fin G.n} (p : Within G.graph P x y) :
    x ∉ F → y ∈ F →
      ∃ S : Finset (Fin G.n), x ∈ S ∧
        (∀ a ∈ S, P a ∧ a ∉ F) ∧
        (∀ a ∈ S, Within G.graph (fun b => b ∈ S) x a) ∧
        (∃ a ∈ S, ∃ b ∈ F, G.graph.Adj a b) := by
  have aux : x ∉ F →
      ∃ S : Finset (Fin G.n), x ∈ S ∧
        (∀ a ∈ S, P a ∧ a ∉ F) ∧
        (∀ a ∈ S, Within G.graph (fun b => b ∈ S) x a) ∧
        ((∃ a ∈ S, ∃ b ∈ F, G.graph.Adj a b) ∨ y ∈ S) := by
    induction p with
    | refl hx =>
        intro hxF
        refine ⟨{x}, by simp, ?_, ?_, Or.inr (by simp)⟩
        · intro a ha
          rw [Finset.mem_singleton.mp ha]
          exact ⟨hx, hxF⟩
        · intro a ha
          rw [Finset.mem_singleton.mp ha]
          exact .refl (by simp)
    | @step b c q e hc ih =>
        intro hxF
        obtain ⟨S, hxS, hS, hroot, hout⟩ := ih hxF
        rcases hout with hcontact | hbS
        · exact ⟨S, hxS, hS, hroot, Or.inl hcontact⟩
        · by_cases hcF : c ∈ F
          · exact ⟨S, hxS, hS, hroot, Or.inl ⟨b, hbS, c, hcF, e⟩⟩
          · have hsub (a : Fin G.n) (ha : a ∈ S) : a ∈ insert c S :=
              Finset.mem_insert.mpr (Or.inr ha)
            refine ⟨insert c S, hsub x hxS, ?_, ?_, Or.inr (by simp)⟩
            · intro a ha
              rcases Finset.mem_insert.mp ha with eq | ha
              · rw [eq]
                exact ⟨hc, hcF⟩
              · exact hS a ha
            · intro a ha
              rcases Finset.mem_insert.mp ha with eq | ha
              · rw [eq]
                exact .step ((hroot b hbS).mono hsub) e (by simp)
              · exact (hroot a ha).mono hsub
  intro hx hy
  obtain ⟨S, hxS, hS, hroot, hout⟩ := aux hx
  rcases hout with hcontact | hyS
  · exact ⟨S, hxS, hS, hroot, hcontact⟩
  · exact ((hS y hyS).2 hy).elim
theorem transfer_distinct_arm_contacts : ∀ (G : Graph) (H K V : Finset (Fin G.n)) (z t u v : Fin G.n) (f : Fin G.n → Fin 6) (l : G.graph.Walk z t), let L := l.support.toFinset; let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun x => x ∈ S) a b; let touch := fun (X Y : Finset (Fin G.n)) => ∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b; l.IsPath → L ⊆ H \ K → u ∈ (H \ K) \ L → V ⊆ (H \ K) \ insert u L → v ∈ V → f z = 2 → f t = 3 → f u = 0 → f v = 5 → (∀ x ∈ V, f x = 1 ∨ f x = 5) → Within G.graph (fun x => x ∈ H \ K ∧ (f x = 2 ∨ f x = 0)) z u → Within G.graph (fun x => x ∈ H \ K ∧ (f x = 3 ∨ f x = 5)) t v → ∃ X Y : Finset (Fin G.n), z ∈ X ∧ t ∈ Y ∧ X ∪ Y ⊆ (H \ K) \ insert u V ∧ Disjoint X Y ∧ conn X ∧ conn Y ∧ touch X Y ∧ touch X {u} ∧ touch Y V := by
  intro G H K V z t u v f l
  dsimp only
  intro _hl hL hu hV hv _hfz _hft hfu _hfv hVcol p q
  let L := l.support.toFinset
  have hWalk : Within G.graph (fun a => a ∈ L) z t := transfer_walk_within G l
  have huL : u ∉ L := (Finset.mem_sdiff.mp hu).2
  have hVL (a : Fin G.n) (ha : a ∈ V) : a ∉ L := by
    intro haL
    exact (Finset.mem_sdiff.mp (hV ha)).2 (Finset.mem_insert.mpr (Or.inr haL))
  have hzU : z ∉ ({u} : Finset (Fin G.n)) := by
    intro hz
    have eq := Finset.mem_singleton.mp hz
    have hzL : z ∈ L := hWalk.start
    rw [eq] at hzL
    exact huL hzL
  have htV : t ∉ V := fun ht => hVL t ht hWalk.finish
  obtain ⟨A, hzA, hA, hAroot, hAu⟩ :=
    transfer_before_contact G _ {u} p hzU (by simp)
  obtain ⟨B, htB, hB, hBroot, hBV⟩ :=
    transfer_before_contact G _ V q htV hv
  have hAV (a : Fin G.n) (ha : a ∈ A) : a ∉ V := by
    intro haV
    rcases (hA a ha).1.2 with hc | hc <;>
      rcases hVcol a haV with hd | hd <;>
      exact absurd (hc.symm.trans hd) (by decide)
  have hAB (a : Fin G.n) (ha : a ∈ A) : a ∉ B := by
    intro hb
    rcases (hA a ha).1.2 with hc | hc <;>
      rcases (hB a hb).1.2 with hd | hd <;>
      exact absurd (hc.symm.trans hd) (by decide)
  obtain ⟨C, _, hC, hCroot, hCB⟩ :=
    transfer_before_contact G (fun a => a ∈ L) B hWalk (hAB z hzA) htB
  have hXroot (a : Fin G.n) (ha : a ∈ A ∪ C) :
      Within G.graph (fun b => b ∈ A ∪ C) z a := by
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hAroot a ha).mono (fun b hb => Finset.mem_union.mpr (Or.inl hb))
    · exact (hCroot a ha).mono (fun b hb => Finset.mem_union.mpr (Or.inr hb))
  have hD (a : Fin G.n) (ha : a ∈ H \ K) (hau : a ≠ u) (haV : a ∉ V) :
      a ∈ (H \ K) \ insert u V := by
    refine Finset.mem_sdiff.mpr ⟨ha, ?_⟩
    intro hin
    rcases Finset.mem_insert.mp hin with eq | hv'
    · exact hau eq
    · exact haV hv'
  refine ⟨A ∪ C, B, Finset.mem_union.mpr (Or.inl hzA), htB,
    ?_, ?_, ?_, ?_, ?_, ?_, hBV⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact hD a (hA a ha).1.1
          (fun eq => (hA a ha).2 (Finset.mem_singleton.mpr eq)) (hAV a ha)
      · have haL : a ∈ L := (hC a ha).1
        refine hD a (hL haL) ?_ (fun haV => hVL a haV haL)
        intro eq
        rw [eq] at haL
        exact huL haL
    · have hau : a ≠ u := by
        intro eq
        have hc : f a = 0 := by rw [eq, hfu]
        rcases (hB a ha).1.2 with hd | hd <;>
          exact absurd (hd.symm.trans hc) (by decide)
      exact hD a (hB a ha).1.1 hau (hB a ha).2
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_union.mp ha with ha | ha
    · exact hAB a ha hb
    · exact (hC a ha).2 hb
  · intro a ha b hb
    exact (hXroot a ha).reverse.trans (hXroot b hb)
  · intro a ha b hb
    exact (hBroot a ha).reverse.trans (hBroot b hb)
  · obtain ⟨a, ha, b, hb, e⟩ := hCB
    exact ⟨a, Finset.mem_union.mpr (Or.inr ha), b, hb, e⟩
  · obtain ⟨a, ha, b, hb, e⟩ := hAu
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha), b, hb, e⟩

end PaperFour.TransferDistinctArmContacts

#print axioms PaperFour.TransferDistinctArmContacts.transfer_distinct_arm_contacts
