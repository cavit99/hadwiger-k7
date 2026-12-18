import PaperFour.FirstExit
import PaperFour.StarWithin

namespace PaperFour.TransferSharedArmRim
open C21 C21.Graph Finset
open scoped Classical
private def transferConnected (G : Graph) (S : Finset (Fin G.n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun a => a ∈ S) x y

private theorem transfer_singleton_connected (G : Graph) (a : Fin G.n) :
    transferConnected G {a} := by
  intro x hx y hy
  have hxy : x = y := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  rw [← hxy]
  exact .refl hx

private theorem transfer_insert_connected (G : Graph) (S : Finset (Fin G.n))
    {a b : Fin G.n} (hb : b ∈ S) (e : G.graph.Adj a b)
    (hS : transferConnected G S) : transferConnected G (insert a S) := by
  have go : ∀ x ∈ insert a S, Within G.graph (fun y => y ∈ insert a S) a x := by
    intro x hx
    rcases mem_insert.mp hx with h | h
    · rw [h]
      exact .refl (by simp)
    · have p : Within G.graph (fun y => y ∈ insert a S) a b :=
        .step (.refl (by simp)) e (mem_insert.mpr (Or.inr hb))
      exact p.trans ((hS b hb x h).mono (fun _ hy => mem_insert.mpr (Or.inr hy)))
  intro x hx y hy
  exact (go x hx).reverse.trans (go y hy)
private theorem transfer_support_cons (G : Graph) {a b c : Fin G.n}
    (e : G.graph.Adj a b) (p : G.graph.Walk b c) :
    (SimpleGraph.Walk.cons e p).support.toFinset = insert a p.support.toFinset := by
  ext x
  simp [SimpleGraph.Walk.support]

private theorem transfer_support_start (G : Graph) {a b : Fin G.n}
    (p : G.graph.Walk a b) : a ∈ p.support.toFinset := by
  cases p <;> simp [SimpleGraph.Walk.support]

private theorem transfer_support_end (G : Graph) {a b : Fin G.n}
    (p : G.graph.Walk a b) : b ∈ p.support.toFinset := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | cons e p ih =>
      rw [transfer_support_cons G e p]
      exact mem_insert.mpr (Or.inr ih)

private theorem transfer_support_connected (G : Graph) {a b : Fin G.n}
    (p : G.graph.Walk a b) : transferConnected G p.support.toFinset := by
  induction p with
  | nil =>
      simp [SimpleGraph.Walk.support]
      apply transfer_singleton_connected
  | cons e p ih =>
      rw [transfer_support_cons G e p]
      exact transfer_insert_connected G _ (transfer_support_start G p) e ih
private theorem transfer_first_contact (G : Graph) (L : Finset (Fin G.n))
    {B : Fin G.n → Prop} {v x : Fin G.n} (hv : v ∉ L)
    (p : Within G.graph B v x) :
    Within G.graph (fun y => B y ∧ y ∉ L) v x ∨
      ∃ a b, Within G.graph (fun y => B y ∧ y ∉ L) v a ∧
        G.graph.Adj a b ∧ b ∈ L ∧ B b := by
  have advance {u a b : Fin G.n} (e : G.graph.Adj a b) (hb : B b)
      (q : Within G.graph (fun y => B y ∧ y ∉ L) u a) :
      Within G.graph (fun y => B y ∧ y ∉ L) u b ∨
        ∃ c d, Within G.graph (fun y => B y ∧ y ∉ L) u c ∧
          G.graph.Adj c d ∧ d ∈ L ∧ B d := by
    by_cases h : b ∈ L
    · exact Or.inr ⟨a, b, q, e, h, hb⟩
    · exact Or.inl (.step q e ⟨hb, h⟩)
  have scan {u y : Fin G.n} (r : Within G.graph B u y) :
      u ∉ L →
        Within G.graph (fun w => B w ∧ w ∉ L) u y ∨
          ∃ a b, Within G.graph (fun w => B w ∧ w ∉ L) u a ∧
            G.graph.Adj a b ∧ b ∈ L ∧ B b := by
    induction r with
    | refl h =>
        intro hu
        exact Or.inl (.refl ⟨h, hu⟩)
    | step q adj hz ih =>
        intro hu
        rcases ih hu with h | h
        · exact advance adj hz h
        · exact Or.inr h
  exact scan p hv

private theorem transfer_arm_contact (G : Graph) (L : Finset (Fin G.n))
    {B : Fin G.n → Prop} {v x : Fin G.n} (hv : v ∉ L) (hx : x ∈ L)
    (p : Within G.graph B v x) :
    ∃ (A : Finset (Fin G.n)) (a b : Fin G.n), v ∈ A ∧ a ∈ A ∧ b ∈ L ∧ B b ∧
      G.graph.Adj a b ∧ (∀ y ∈ A, B y ∧ y ∉ L) ∧ transferConnected G A := by
  rcases transfer_first_contact G L hv p with h | ⟨a, b, q, e, hb, hB⟩
  · exact (h.finish.2 hx).elim
  · obtain ⟨w, hw⟩ := C21.Within.asWalk (S := {y | B y ∧ y ∉ L}) q
    refine ⟨w.support.toFinset, a, b, transfer_support_end G w,
      transfer_support_start G w, hb, hB, e, ?_, transfer_support_connected G w⟩
    intro y hy
    exact hw y (List.mem_toFinset.mp hy)
private theorem transfer_rim_split (G : Graph) {z t : Fin G.n}
    (l : G.graph.Walk z t) (c d : Fin G.n) :
    l.support.Nodup → c ∈ l.support.toFinset → d ∈ l.support.toFinset → c ≠ d →
    ∃ X Y : Finset (Fin G.n), z ∈ X ∧ t ∈ Y ∧ X ∪ Y = l.support.toFinset ∧
      Disjoint X Y ∧ transferConnected G X ∧ transferConnected G Y ∧
      (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧
      ((c ∈ X ∧ d ∈ Y) ∨ (d ∈ X ∧ c ∈ Y)) := by
  induction l with
  | nil =>
      intro _ hc hd hcd
      simp [SimpleGraph.Walk.support] at hc hd
      exact (hcd (hc.trans hd.symm)).elim
  | @cons a b u e p ih =>
      rw [transfer_support_cons G e p]
      intro hn hc hd hcd
      have hn' : a ∉ p.support ∧ p.support.Nodup := List.nodup_cons.mp hn
      have ha : a ∉ p.support.toFinset := fun h => hn'.1 (List.mem_toFinset.mp h)
      have tail {x : Fin G.n} (hx : x ∈ insert a p.support.toFinset) (hne : x ≠ a) :
          x ∈ p.support.toFinset := (mem_insert.mp hx).resolve_left hne
      by_cases hhead : c = a ∨ d = a
      · refine ⟨{a}, p.support.toFinset, by simp, transfer_support_end G p, ?_, ?_,
          transfer_singleton_connected G a, transfer_support_connected G p,
          ⟨a, by simp, b, transfer_support_start G p, e⟩, ?_⟩
        · ext x
          simp only [mem_union, mem_singleton, mem_insert]
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          have hxa : x = a := mem_singleton.mp hx
          apply ha
          rw [← hxa]
          exact hy
        · rcases hhead with h | h
          · exact Or.inl ⟨mem_singleton.mpr h, tail hd (fun he => hcd (h.trans he.symm))⟩
          · exact Or.inr ⟨mem_singleton.mpr h, tail hc (fun he => hcd (he.trans h.symm))⟩
      · have hc' := tail hc (fun h => hhead (Or.inl h))
        have hd' := tail hd (fun h => hhead (Or.inr h))
        obtain ⟨X, Y, hbX, huY, hXY, hdisj, hX, hY, hE, hmark⟩ :=
          ih hn'.2 hc' hd' hcd
        refine ⟨insert a X, Y, by simp, huY, ?_, ?_,
          transfer_insert_connected G X hbX e hX, hY, ?_, ?_⟩
        · ext x
          have hmem : x ∈ X ∪ Y ↔ x ∈ p.support.toFinset := by rw [hXY]
          simp only [mem_union, mem_insert] at hmem ⊢
          rw [← hmem, or_assoc]
        · apply Finset.disjoint_left.mpr
          intro x hx hy
          rcases mem_insert.mp hx with h | h
          · apply ha
            rw [← h, ← hXY]
            exact mem_union.mpr (Or.inr hy)
          · exact Finset.disjoint_left.mp hdisj h hy
        · obtain ⟨x, hx, y, hy, he⟩ := hE
          exact ⟨x, mem_insert.mpr (Or.inr hx), y, hy, he⟩
        · rcases hmark with h | h
          · exact Or.inl ⟨mem_insert.mpr (Or.inr h.1), h.2⟩
          · exact Or.inr ⟨mem_insert.mpr (Or.inr h.1), h.2⟩
private theorem transfer_union_connected (G : Graph) (A B : Finset (Fin G.n))
    {v : Fin G.n} (hvA : v ∈ A) (hvB : v ∈ B)
    (hA : transferConnected G A) (hB : transferConnected G B) :
    transferConnected G (A ∪ B) := by
  have go : ∀ x ∈ A ∪ B, Within G.graph (fun y => y ∈ A ∪ B) v x := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (hA v hvA x hx).mono (fun _ hy => mem_union.mpr (Or.inl hy))
    · exact (hB v hvB x hx).mono (fun _ hy => mem_union.mpr (Or.inr hy))
  intro x hx y hy
  exact (go x hx).reverse.trans (go y hy)

theorem transfer_shared_arm_rim : ∀ (G : Graph) (H K V : Finset (Fin G.n)) (z t v : Fin G.n) (f : Fin G.n → Fin 6) (l : G.graph.Walk z t), z ≠ t → l.IsPath → let L := l.support.toFinset; L ⊆ H \ K → V ⊆ (H \ K) \ L → v ∈ V → (∀ x ∈ V, ∀ y ∈ V, Within G.graph (fun a => a ∈ V) x y) → f v = 0 → (∀ x ∈ L, f x = 2 ∨ f x = 3) → Within G.graph (fun x => x ∈ H \ K ∧ (f x = 0 ∨ f x = 2)) v z → Within G.graph (fun x => x ∈ H \ K ∧ (f x = 0 ∨ f x = 3)) v t → ∃ X Y W : Finset (Fin G.n), z ∈ X ∧ t ∈ Y ∧ X ∪ Y = L ∧ Disjoint X Y ∧ V ⊆ W ∧ W ⊆ (H \ K) \ L ∧ (∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = W → ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun x => x ∈ S) a b) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ Y, G.graph.Adj a b) := by
  intro G H K V z t v f l _ hp
  dsimp only
  intro _ hV hv hVC _ hf p q
  let L := l.support.toFinset
  have hvL : v ∉ L := (mem_sdiff.mp (hV hv)).2
  obtain ⟨A, a, c, hvA, haA, hcL, hcB, eac, hA, hAC⟩ :=
    transfer_arm_contact G L hvL (transfer_support_start G l) p
  obtain ⟨B, b, d, hvB, hbB, hdL, hdB, ebd, hB, hBC⟩ :=
    transfer_arm_contact G L hvL (transfer_support_end G l) q
  have hzero (x : Fin G.n) (hx : x ∈ L) : f x ≠ 0 := by
    rcases hf x hx with h | h <;> rw [h] <;> decide
  have hc2 : f c = 2 := hcB.2.resolve_left (hzero c hcL)
  have hd3 : f d = 3 := hdB.2.resolve_left (hzero d hdL)
  have hcd : c ≠ d := by
    intro h
    exact (by decide : (2 : Fin 6) ≠ 3)
      (hc2.symm.trans ((congrArg f h).trans hd3))
  have hn : l.support.Nodup := by
    first
    | exact hp
    | exact hp.support_nodup
    | exact hp.nodup_support
    | exact SimpleGraph.Walk.isPath_def.mp hp
  obtain ⟨X, Y, hzX, htY, hXY, hdisj, hXC, hYC, hE, hmark⟩ :=
    transfer_rim_split G l c d hn hcL hdL hcd
  let W := (V ∪ A) ∪ B
  have hVW : V ⊆ W := fun _ hx => mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hx)))
  have haW : a ∈ W := mem_union.mpr (Or.inl (mem_union.mpr (Or.inr haA)))
  have hbW : b ∈ W := mem_union.mpr (Or.inr hbB)
  have hW : W ⊆ (H \ K) \ L := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact hV hx
      · exact mem_sdiff.mpr ⟨(hA x hx).1.1, (hA x hx).2⟩
    · exact mem_sdiff.mpr ⟨(hB x hx).1.1, (hB x hx).2⟩
  have hvVA : v ∈ V ∪ A := mem_union.mpr (Or.inl hv)
  have hWC : transferConnected G W :=
    transfer_union_connected G (V ∪ A) B hvVA hvB
      (transfer_union_connected G V A hv hvA hVC hAC) hBC
  refine ⟨X, Y, W, hzX, htY, hXY, hdisj, hVW, hW, ?_, hE, ?_⟩
  · intro S hS
    rcases hS with hS | hS | hS
    · rw [hS]
      exact hXC
    · rw [hS]
      exact hYC
    · rw [hS]
      exact hWC
  · rcases hmark with ⟨hcX, hdY⟩ | ⟨hdX, hcY⟩
    · exact ⟨⟨a, haW, c, hcX, eac⟩, ⟨b, hbW, d, hdY, ebd⟩⟩
    · exact ⟨⟨b, hbW, d, hdX, ebd⟩, ⟨a, haW, c, hcY, eac⟩⟩

end PaperFour.TransferSharedArmRim

#print axioms PaperFour.TransferSharedArmRim.transfer_shared_arm_rim
