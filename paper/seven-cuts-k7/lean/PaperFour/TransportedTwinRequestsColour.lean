import PaperFour.TwoAdjacent
import PaperFour.TwoBlockRetainedColour
import PaperFour.BagModel

namespace PaperFour.TransportedTwinRequestsColour
open C21 C21.Graph Finset
open scoped Classical
theorem transported_request_block (G : Graph)
    (A T H : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (M : Fin 7 → Finset (Fin G.n)) (P : Finset (Fin 7))
    (hAT : Disjoint A T) (hH : H ⊆ A) (hne : H.Nonempty)
    (ht : ∀ i, t i ∈ T)
    (hM : ∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A)
    (hHconn : ∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v)
    (hMconn : ∀ i, ∀ u ∈ M i, ∀ v ∈ M i,
      Within G.graph (fun z => z ∈ M i) u v)
    (htouch : ∀ i ∈ P, ∃ u ∈ M i, ∃ v ∈ H, G.graph.Adj u v) :
    let X := H ∪ P.biUnion M
    X.Nonempty ∧ X ⊆ A ∪ T ∧
      (∀ x ∈ T, x ∈ X ↔ ∃ i ∈ P, t i = x) ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      ∀ D : Finset (Fin G.n), Disjoint H D →
        (∀ i ∈ P, Disjoint (M i) D) → Disjoint X D := by
  classical
  let X := H ∪ P.biUnion M
  change X.Nonempty ∧ X ⊆ A ∪ T ∧
    (∀ x ∈ T, x ∈ X ↔ ∃ i ∈ P, t i = x) ∧
    (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
    ∀ D : Finset (Fin G.n), Disjoint H D →
      (∀ i ∈ P, Disjoint (M i) D) → Disjoint X D
  have hmem {x : Fin G.n} : x ∈ X ↔ x ∈ H ∨ ∃ i ∈ P, x ∈ M i := by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
  have hHX : H ⊆ X := fun _ hx => hmem.mpr (Or.inl hx)
  have hMX (i : Fin 7) (hi : i ∈ P) : M i ⊆ X :=
    fun _ hx => hmem.mpr (Or.inr ⟨i, hi, hx⟩)
  obtain ⟨a, ha⟩ := hne
  refine ⟨⟨a, hHX ha⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hmem.mp hx with hxH | ⟨i, hi, hxM⟩
    · exact Finset.mem_union_left _ (hH hxH)
    · rcases Finset.mem_insert.mp ((hM i).2 hxM) with heq | hxA
      · exact Finset.mem_union_right _ (heq.symm ▸ ht i)
      · exact Finset.mem_union_left _ hxA
  · intro x hxT
    constructor
    · intro hx
      rcases hmem.mp hx with hxH | ⟨i, hi, hxM⟩
      · exact (Finset.disjoint_left.mp hAT (hH hxH) hxT).elim
      · rcases Finset.mem_insert.mp ((hM i).2 hxM) with heq | hxA
        · exact ⟨i, hi, heq.symm⟩
        · exact (Finset.disjoint_left.mp hAT hxA hxT).elim
    · rintro ⟨i, hi, heq⟩
      rw [← heq]
      exact hMX i hi (hM i).1
  · have hreach : ∀ x ∈ X, Within G.graph (fun z => z ∈ X) a x := by
      intro x hx
      rcases hmem.mp hx with hxH | ⟨i, hi, hxM⟩
      · exact (hHconn a ha x hxH).mono (fun _ hz => hHX hz)
      · obtain ⟨u, hu, v, hv, huv⟩ := htouch i hi
        have hav : Within G.graph (fun z => z ∈ X) a v :=
          (hHconn a ha v hv).mono (fun _ hz => hHX hz)
        have hau : Within G.graph (fun z => z ∈ X) a u :=
          Within.step hav huv.symm (hMX i hi hu)
        exact hau.trans ((hMconn i u hu x hxM).mono (fun _ hz => hMX i hi hz))
    intro u hu v hv
    exact (hreach u hu).reverse.trans (hreach v hv)
  · intro D hHD hMD
    apply Finset.disjoint_left.mpr
    intro x hx hxD
    rcases hmem.mp hx with hxH | ⟨i, hi, hxM⟩
    · exact Finset.disjoint_left.mp hHD hxH hxD
    · exact Finset.disjoint_left.mp (hMD i hi) hxM hxD
abbrev TransportedTwinIndex {V : Type*} (B : Finset V) (P Q : Finset (Fin 7)) :=
  Bool ⊕ ({i : Fin 7 // i ∉ P ∧ i ∉ Q} ⊕ {b : V // b ∈ B})

def transportedTwinBag (G : Graph) (B H L : Finset (Fin G.n))
    (M : Fin 7 → Finset (Fin G.n)) (P Q : Finset (Fin 7)) :
    TransportedTwinIndex B P Q → Finset (Fin G.n)
  | .inl false => H ∪ P.biUnion M
  | .inl true => L ∪ Q.biUnion M
  | .inr (.inl i) => M i.val
  | .inr (.inr b) => {b.val}

theorem transported_twin_bags (G : Graph) (A B T H L : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (P Q : Finset (Fin 7))
    (hAB : Disjoint A B)
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ht : ∀ i, t i ∈ T)
    (hM : ∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A)
    (hMdis : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hMconn : ∀ i, ∀ u ∈ M i, ∀ v ∈ M i,
      Within G.graph (fun z => z ∈ M i) u v)
    (hH : H ⊆ A) (hL : L ⊆ A) (hHL : Disjoint H L)
    (hMHL : ∀ i, Disjoint (M i) H ∧ Disjoint (M i) L)
    (hconn : ∀ W ∈ [H, L], ∀ u ∈ W, ∀ v ∈ W,
      Within G.graph (fun z => z ∈ W) u v)
    (hPQ : Disjoint P Q)
    (hHLtouch : ∃ u ∈ H, ∃ v ∈ L, G.graph.Adj u v)
    (hP : ∀ i ∈ P, ∃ u ∈ M i, ∃ v ∈ H, G.graph.Adj u v)
    (hQ : ∀ i ∈ Q, ∃ u ∈ M i, ∃ v ∈ L, G.graph.Adj u v) :
    let F := transportedTwinBag G B H L M P Q
    (∀ i, (F i).Nonempty) ∧
      (∀ i, ∀ u ∈ F i, ∀ v ∈ F i, Within G.graph (fun z => z ∈ F i) u v) ∧
      ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
  classical
  let F := transportedTwinBag G B H L M P Q
  let X := H ∪ P.biUnion M
  let Y := L ∪ Q.biUnion M
  change (∀ i, (F i).Nonempty) ∧
    (∀ i, ∀ u ∈ F i, ∀ v ∈ F i, Within G.graph (fun z => z ∈ F i) u v) ∧
    ∀ i j, i ≠ j → Disjoint (F i) (F j)
  have hAT : Disjoint A T := Finset.disjoint_left.mpr
    (fun {x} hxA hxT => ((hT x).mp hxT).1 hxA)
  obtain ⟨a, ha, b, hb, _⟩ := hHLtouch
  obtain ⟨hXne, hXsub, _, hXconn, hXdis⟩ :=
    transported_request_block G A T H t M P hAT hH ⟨a, ha⟩ ht hM
      (hconn H (by simp)) hMconn hP
  obtain ⟨hYne, hYsub, _, hYconn, hYdis⟩ :=
    transported_request_block G A T L t M Q hAT hL ⟨b, hb⟩ ht hM
      (hconn L (by simp)) hMconn hQ
  have hXY : Disjoint X Y := by
    apply hXdis Y
    · exact (hYdis H hHL.symm (fun i _ => (hMHL i).1)).symm
    · intro i hi
      apply Disjoint.symm
      apply hYdis (M i) (hMHL i).2.symm
      intro j hj
      apply hMdis j i
      intro heq
      exact Finset.disjoint_left.mp hPQ hi (heq ▸ hj)
  have hXM (i : Fin 7) (hi : i ∉ P) : Disjoint X (M i) := by
    apply hXdis (M i) (hMHL i).1.symm
    intro j hj
    exact hMdis j i (fun heq => hi (heq ▸ hj))
  have hYM (i : Fin 7) (hi : i ∉ Q) : Disjoint Y (M i) := by
    apply hYdis (M i) (hMHL i).2.symm
    intro j hj
    exact hMdis j i (fun heq => hi (heq ▸ hj))
  have hMsub (i : Fin 7) : M i ⊆ A ∪ T := by
    intro x hx
    rcases Finset.mem_insert.mp ((hM i).2 hx) with heq | hxA
    · exact Finset.mem_union_right _ (heq.symm ▸ ht i)
    · exact Finset.mem_union_left _ hxA
  have hkeep {D : Finset (Fin G.n)} (hD : D ⊆ A ∪ T)
      {z : Fin G.n} (hz : z ∈ B) : Disjoint D {z} := by
    apply Finset.disjoint_left.mpr
    intro x hx hsingle
    have heq : x = z := Finset.mem_singleton.mp hsingle
    have hxB : x ∈ B := heq.symm ▸ hz
    rcases Finset.mem_union.mp (hD hx) with hxA | hxT
    · exact Finset.disjoint_left.mp hAB hxA hxB
    · exact ((hT x).mp hxT).2 hxB
  refine ⟨?_, ?_, ?_⟩
  · rintro (e | (i | z))
    · cases e
      · exact hXne
      · exact hYne
    · exact ⟨t i.val, (hM i.val).1⟩
    · exact ⟨z.val, Finset.mem_singleton_self _⟩
  · rintro (e | (i | z))
    · cases e
      · exact hXconn
      · exact hYconn
    · exact hMconn i.val
    · intro u hu v hv
      have hu' : u = z.val := Finset.mem_singleton.mp hu
      have hv' : v = z.val := Finset.mem_singleton.mp hv
      rw [hu', hv']
      exact Within.refl (Finset.mem_singleton_self _)
  · rintro (e | (i | z)) (d | (j | w)) hne
    · cases e <;> cases d
      · exact (hne rfl).elim
      · exact hXY
      · exact hXY.symm
      · exact (hne rfl).elim
    · cases e
      · exact hXM j.val j.property.1
      · exact hYM j.val j.property.2
    · cases e
      · exact hkeep hXsub w.property
      · exact hkeep hYsub w.property
    · cases d
      · exact (hXM i.val i.property.1).symm
      · exact (hYM i.val i.property.2).symm
    · change Disjoint (M i.val) (M j.val)
      apply hMdis
      intro heq
      have hij : i = j := Subtype.ext heq
      exact hne (congrArg (fun k => Sum.inr (Sum.inl k)) hij)
    · exact hkeep (hMsub i.val) w.property
    · cases d
      · exact (hkeep hXsub z.property).symm
      · exact (hkeep hYsub z.property).symm
    · exact (hkeep (hMsub j.val) z.property).symm
    · change Disjoint ({z.val} : Finset (Fin G.n)) {w.val}
      apply Finset.disjoint_left.mpr
      intro x hxz hxw
      have heq : z.val = w.val :=
        (Finset.mem_singleton.mp hxz).symm.trans (Finset.mem_singleton.mp hxw)
      have hzw : z = w := Subtype.ext heq
      exact hne (congrArg (fun k => Sum.inr (Sum.inr k)) hzw)
theorem transported_twin_index_card_lt (G : Graph) (A B T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (P Q : Finset (Fin 7))
    (hAB : Disjoint A B) (hA : 3 ≤ A.card)
    (hT : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (htinj : Function.Injective t) (ht : ∀ i, t i ∈ T) :
    Fintype.card (TransportedTwinIndex B P Q) < G.n := by
  let e : Fin 7 → {x : Fin G.n // x ∈ T} := fun i => ⟨t i, ht i⟩
  have he : Function.Injective e := by
    intro i j hij
    exact htinj (congrArg Subtype.val hij)
  have hTcard : 7 ≤ T.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective e he
  have hfree : Fintype.card {i : Fin 7 // i ∉ P ∧ i ∉ Q} ≤ 7 := by
    let p : {i : Fin 7 // i ∉ P ∧ i ∉ Q} → Fin 7 := Subtype.val
    have hp : Function.Injective p := fun _ _ hij => Subtype.ext hij
    simpa using Fintype.card_le_of_injective p hp
  have hdis : Disjoint (A ∪ B) T := by
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    obtain ⟨hxA, hxB⟩ := (hT x).mp hxT
    exact (Finset.mem_union.mp hx).elim hxA hxB
  have hall : A ∪ B ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxB)
    exact Finset.mem_union_right _ ((hT x).mpr ⟨hxA, hxB⟩)
  have htotal : A.card + B.card + T.card = G.n := by
    rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hdis, hall]
    simp
  rw [show Fintype.card (TransportedTwinIndex B P Q) =
      2 + (Fintype.card {i : Fin 7 // i ∉ P ∧ i ∉ Q} + B.card) by
    simp [TransportedTwinIndex, Fintype.card_sum, Fintype.card_coe]]
  omega
theorem transported_twin_readout (G : Graph) (B T H L : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (P Q : Finset (Fin 7))
    (hBT : Disjoint B T) (htinj : Function.Injective t)
    (ht : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (hM : ∀ i, t i ∈ M i) (hPQ : Disjoint P Q)
    (hPind : ∀ i ∈ P, ∀ j ∈ P, ¬ G.graph.Adj (t i) (t j))
    (hQind : ∀ i ∈ Q, ∀ j ∈ Q, ¬ G.graph.Adj (t i) (t j))
    (hHL : ∃ u ∈ H, ∃ v ∈ L, G.graph.Adj u v)
    (c : TransportedTwinIndex B P Q → Fin 6)
    (hc : let F := transportedTwinBag G B H L M P Q
      ∀ i j, i ≠ j →
        (∃ u ∈ F i, ∃ v ∈ F j, G.graph.Adj u v) → c i ≠ c j) :
    let touch := fun (X Y : Finset (Fin G.n)) =>
      ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y
    ∃ (f : Fin G.n → Fin 6) (h l : Fin 6),
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      h ≠ l ∧ (∀ i ∈ P, f (t i) = h) ∧ (∀ i ∈ Q, f (t i) = l) ∧
      (∀ i, i ∉ P → touch (M i) H → f (t i) ≠ h) ∧
      (∀ i, i ∉ Q → touch (M i) L → f (t i) ≠ l) := by
  classical
  let F := transportedTwinBag G B H L M P Q
  let k (i : Fin 7) : TransportedTwinIndex B P Q :=
    if hp : i ∈ P then .inl false
    else if hq : i ∈ Q then .inl true
    else .inr (.inl ⟨i, hp, hq⟩)
  let s (x : Fin G.n) (hx : x ∈ B) : TransportedTwinIndex B P Q :=
    .inr (.inr ⟨x, hx⟩)
  have hkP (i : Fin 7) (hi : i ∈ P) : k i = .inl false := by
    simp [k, hi]
  have hkQ (i : Fin 7) (hi : i ∈ Q) : k i = .inl true := by
    have hn : i ∉ P := fun hp => Finset.disjoint_left.mp hPQ hp hi
    simp [k, hn, hi]
  have hkM (i : Fin 7) : M i ⊆ F (k i) := by
    intro x hx
    by_cases hp : i ∈ P
    · rw [hkP i hp]
      change x ∈ H ∪ P.biUnion M
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hp, hx⟩)
    by_cases hq : i ∈ Q
    · rw [hkQ i hq]
      change x ∈ L ∪ Q.biUnion M
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hq, hx⟩)
    · have hk : k i = .inr (.inl ⟨i, hp, hq⟩) := by simp [k, hp, hq]
      rw [hk]
      exact hx
  have hkAdj (i j : Fin 7) (he : G.graph.Adj (t i) (t j)) : k i ≠ k j := by
    intro heq
    by_cases hiP : i ∈ P <;> by_cases hjP : j ∈ P <;>
      by_cases hiQ : i ∈ Q <;> by_cases hjQ : j ∈ Q <;>
      simp [k, hiP, hjP, hiQ, hjQ] at heq <;>
      first
      | exact hPind i hiP j hjP he
      | exact hQind i hiQ j hjQ he
      | exact (G.graph.ne_of_adj he) (congrArg t heq)
  let r (x : Fin G.n) (hx : x ∈ T) : Fin 7 := Classical.choose ((ht x).mp hx)
  have hr (x : Fin G.n) (hx : x ∈ T) : t (r x hx) = x :=
    Classical.choose_spec ((ht x).mp hx)
  let f (x : Fin G.n) : Fin 6 :=
    if hx : x ∈ B then c (s x hx)
    else if hx' : x ∈ T then c (k (r x hx'))
    else c (.inl false)
  have hfB (x : Fin G.n) (hx : x ∈ B) : f x = c (s x hx) := by
    simp [f, hx]
  have hfT (i : Fin 7) : f (t i) = c (k i) := by
    have hi : t i ∈ T := (ht (t i)).mpr ⟨i, rfl⟩
    have hn : t i ∉ B := fun hb => Finset.disjoint_left.mp hBT hb hi
    have hri : r (t i) hi = i := htinj (hr (t i) hi)
    simp only [f, dif_neg hn, dif_pos hi, hri]
  have hs (x : Fin G.n) (hx : x ∈ B) : x ∈ F (s x hx) :=
    Finset.mem_singleton_self _
  have hbtAdj (x : Fin G.n) (hx : x ∈ B) (i : Fin 7)
      (he : G.graph.Adj x (t i)) : f x ≠ f (t i) := by
    rw [hfB x hx, hfT i]
    apply hc _ _ _ ⟨x, hs x hx, t i, hkM i (hM i), he⟩
    by_cases hp : i ∈ P <;> by_cases hq : i ∈ Q <;> simp [s, k, hp, hq]
  refine ⟨f, c (.inl false), c (.inl true), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy he
    rcases Finset.mem_union.mp hx with hxB | hxT
    · rcases Finset.mem_union.mp hy with hyB | hyT
      · rw [hfB x hxB, hfB y hyB]
        apply hc _ _ _ ⟨x, hs x hxB, y, hs y hyB, he⟩
        intro heq
        exact (G.graph.ne_of_adj he) (by simpa [s] using heq)
      · obtain ⟨j, hj⟩ := (ht y).mp hyT
        rw [← hj] at he ⊢
        exact hbtAdj x hxB j he
    · obtain ⟨i, hi⟩ := (ht x).mp hxT
      rw [← hi] at he ⊢
      rcases Finset.mem_union.mp hy with hyB | hyT
      · exact (hbtAdj y hyB i he.symm).symm
      · obtain ⟨j, hj⟩ := (ht y).mp hyT
        rw [← hj] at he ⊢
        rw [hfT i, hfT j]
        exact hc _ _ (hkAdj i j he) ⟨t i, hkM i (hM i), t j, hkM j (hM j), he⟩
  · obtain ⟨u, hu, v, hv, he⟩ := hHL
    exact hc _ _ (by simp)
      ⟨u, Finset.mem_union_left _ hu, v, Finset.mem_union_left _ hv, he⟩
  · intro i hi
    rw [hfT i, hkP i hi]
  · intro i hi
    rw [hfT i, hkQ i hi]
  · rintro i hi ⟨u, hu, v, hv, he⟩
    rw [hfT i]
    apply hc _ _ _ ⟨u, hkM i hu, v, Finset.mem_union_left _ hv, he⟩
    by_cases hq : i ∈ Q <;> simp [k, hi, hq]
  · rintro i hi ⟨u, hu, v, hv, he⟩
    rw [hfT i]
    apply hc _ _ _ ⟨u, hkM i hu, v, Finset.mem_union_left _ hv, he⟩
    by_cases hp : i ∈ P <;> simp [k, hp, hi]

theorem transported_twin_requests_colour : ∀ (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (P Q : Finset (Fin 7)), SevenColour.CriticalAt 6 G → G.Separated A B → 3 ≤ A.card → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A) → (∀ i j, i ≠ j → Disjoint (M i) (M j)) → (∀ i, ∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y) → H ⊆ A → L ⊆ A → Disjoint H L → (∀ i, Disjoint (M i) H ∧ Disjoint (M i) L) → (∀ X ∈ [H,L], ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) → Disjoint P Q → (∀ i ∈ P, ∀ j ∈ P, ¬ G.graph.Adj (t i) (t j)) → (∀ i ∈ Q, ∀ j ∈ Q, ¬ G.graph.Adj (t i) (t j)) → let touch := fun (X Y : Finset (Fin G.n)) => ∃ x ∈ X, ∃ y ∈ Y, G.graph.Adj x y; touch H L → (∀ i ∈ P, touch (M i) H) → (∀ i ∈ Q, touch (M i) L) → ∃ (f : Fin G.n → Fin 6) (h l : Fin 6), (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ h ≠ l ∧ (∀ i ∈ P, f (t i) = h) ∧ (∀ i ∈ Q, f (t i) = l) ∧ (∀ i, i ∉ P → touch (M i) H → f (t i) ≠ h) ∧ (∀ i, i ∉ Q → touch (M i) L → f (t i) ≠ l) := by
  classical
  intro G A B T H L t M P Q hcrit hsep hA hT htinj ht hM hMdis hMconn
    hH hL hHL hMHL hconn hPQ hPind hQind
  dsimp only
  intro hHLtouch hP hQ
  have htT : ∀ i, t i ∈ T := fun i => (ht (t i)).mpr ⟨i, rfl⟩
  have hBT : Disjoint B T := Finset.disjoint_left.mpr
    (fun {x} hxB hxT => ((hT x).mp hxT).2 hxB)
  let F := transportedTwinBag G B H L M P Q
  obtain ⟨hFne, hFconn, hFdis⟩ :=
    transported_twin_bags G A B T H L t M P Q hsep.1 hT htT hM hMdis hMconn
      hH hL hHL hMHL hconn hPQ hHLtouch hP hQ
  have hcard : Fintype.card (TransportedTwinIndex B P Q) < G.n :=
    transported_twin_index_card_lt G A B T t P Q hsep.1 hA hT htinj htT
  let m : ℕ := Fintype.card (TransportedTwinIndex B P Q)
  let e : TransportedTwinIndex B P Q ≃ Fin m :=
    Fintype.equivFin (TransportedTwinIndex B P Q)
  let Kgraph : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ∃ u ∈ F (e.symm a), ∃ v ∈ F (e.symm b), G.graph.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, huv⟩ => ⟨hne.symm, v, hv, u, hu, huv.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let K : Graph := ⟨m, Kgraph⟩
  have hKminor : K.Minor G := by
    refine ⟨{
      bag := fun a z => z ∈ F (e.symm a)
      inhabited := fun a => hFne (e.symm a)
      exclusive := by
        intro a b z hza hzb
        by_contra hab
        have hne : e.symm a ≠ e.symm b := fun heq => hab (e.symm.injective heq)
        exact Finset.disjoint_left.mp (hFdis (e.symm a) (e.symm b) hne) hza hzb
      connected := fun {a} x y hx hy => hFconn (e.symm a) x hx y hy
      contact := fun {a b} hab => by
        obtain ⟨_, u, hu, v, hv, huv⟩ := hab
        exact ⟨u, v, hu, hv, huv⟩
    }⟩
  have hKproper : K.ProperMinor G := by
    refine ⟨hKminor, ?_⟩
    rintro ⟨iso⟩
    have heq : m = G.n := by
      simpa [K] using Fintype.card_congr iso.toEquiv
    omega
  obtain ⟨col⟩ := hcrit.2 K hKproper
  let c : TransportedTwinIndex B P Q → Fin 6 := fun i => col (e i)
  have hc : ∀ i j, i ≠ j →
      (∃ u ∈ F i, ∃ v ∈ F j, G.graph.Adj u v) → c i ≠ c j := by
    intro i j hij htouch
    apply col.valid
    refine ⟨fun heq => hij (e.injective heq), ?_⟩
    simpa [e.symm_apply_apply] using htouch
  exact transported_twin_readout G B T H L t M P Q hBT htinj ht
    (fun i => (hM i).1) hPQ hPind hQind hHLtouch c hc

end PaperFour.TransportedTwinRequestsColour

#print axioms PaperFour.TransportedTwinRequestsColour.transported_twin_requests_colour
