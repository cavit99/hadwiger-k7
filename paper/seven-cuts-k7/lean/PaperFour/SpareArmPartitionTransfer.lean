import PaperFour.PairPrescription
import PaperFour.MonoPrescription
import PaperFour.LinkedColours

namespace PaperFour.SpareArmPartitionTransfer
open C21 C21.Graph Finset
open scoped Classical
private theorem arm_union_within {G : Graph} {C R : Finset (Fin G.n)}
    (hc : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y)
    (hr : ∀ x ∈ R, ∃ y ∈ C, G.graph.Adj x y) :
    ∀ x ∈ C ∪ R, ∀ y ∈ C ∪ R, Within G.graph (fun z => z ∈ C ∪ R) x y := by
  have reach (x) (hx : x ∈ C ∪ R) :
      ∃ v ∈ C, Within G.graph (fun z => z ∈ C ∪ R) v x := by
    rcases Finset.mem_union.mp hx with h | h
    · exact ⟨x, h, .refl hx⟩
    · obtain ⟨v, hv, e⟩ := hr x h
      exact ⟨v, hv, .step (.refl (Finset.mem_union.mpr (Or.inl hv))) e.symm hx⟩
  intro x hx y hy
  obtain ⟨u, hu, px⟩ := reach x hx
  obtain ⟨v, hv, py⟩ := reach y hy
  exact px.reverse.trans
    (((hc u hu v hv).mono (fun _ h => Finset.mem_union.mpr (Or.inl h))).trans py)

private theorem arm_within_reachable {V : Type} {H : SimpleGraph V}
    {S : Set V} {x y : V} (p : Within H (fun z => z ∈ S) x y) :
    (H.induce S).Reachable ⟨x, p.start⟩ ⟨y, p.finish⟩ := by
  induction p with
  | refl => exact ⟨.nil⟩
  | @step y z q e hz ih =>
    obtain ⟨w⟩ := ih
    have ez : (H.induce S).Adj ⟨y, q.finish⟩ ⟨z, hz⟩ := e
    exact ⟨w.append (.cons ez .nil)⟩
private theorem arm_fibre_colouring (G : Graph) {W : Type} [Finite W]
    (π : Fin G.n → W) (hsurj : Function.Surjective π)
    (hc : G.Critical) (horder : Paper2.order W < Paper2.order (Fin G.n))
    (hconn : ∀ i : W, (G.graph.induce (π ⁻¹' {i})).Connected) :
    ∃ c : W → Fin 6, ∀ a b : Fin G.n,
      π a ≠ π b → G.graph.Adj a b → c (π a) ≠ c (π b) := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  let eW := Fintype.equivFin W
  let ψ (a : Fin G.n) := eW (π a)
  let F (i : Fin (Fintype.card W)) : Set (Fin G.n) := ψ ⁻¹' {i}
  have hfs (i : Fin (Fintype.card W)) : F i = π ⁻¹' {eW.symm i} := by
    ext a
    change eW (π a) = i ↔ π a = eW.symm i
    constructor
    · intro h
      rw [← h, eW.symm_apply_apply]
    · intro h
      rw [h, eW.apply_symm_apply]
  have hfn (i : Fin (Fintype.card W)) : (F i).Nonempty := by
    obtain ⟨a, ha⟩ := hsurj (eW.symm i)
    refine ⟨a, ?_⟩
    rw [hfs i]
    exact ha
  have hfn' (i : Fin (Fintype.card W)) : Nonempty (F i) := by
    obtain ⟨a, ha⟩ := hfn i
    exact ⟨⟨a, ha⟩⟩
  have hfd : Pairwise (fun i j : Fin (Fintype.card W) => Disjoint (F i) (F j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact hij ((show ψ a = i from ha).symm.trans (show ψ a = j from hb))
  have hfc (i : Fin (Fintype.card W)) : (G.graph.induce (F i)).Connected := by
    rw [hfs i]
    exact hconn (eW.symm i)
  let H : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j => i ≠ j ∧ ∃ a ∈ F i, ∃ b ∈ F j, G.graph.Adj a b
      symm := by
        constructor
        rintro i j ⟨hne, a, ha, b, hb, e⟩
        exact ⟨hne.symm, b, hb, a, ha, e.symm⟩
      loopless := by
        constructor
        rintro i ⟨hne, _⟩
        exact hne rfl }
  have hlink (i j) (e : H.Adj i j) : ∃ a ∈ F i, ∃ b ∈ F j, G.graph.Adj a b := e.2
  have hlink' (i j) (e : H.Adj i j) : ∃ a b, a ∈ F i ∧ b ∈ F j ∧ G.graph.Adj a b := by
    obtain ⟨a, ha, b, hb, hab⟩ := hlink i j e
    exact ⟨a, b, ha, hb, hab⟩
  have hlt : Fintype.card W < Fintype.card (Fin G.n) := by
    have hord (X : Type) [Finite X] [Fintype X] : Paper2.order X = Fintype.card X := by
      first
      | exact Nat.card_eq_fintype_card
      | unfold Paper2.order
        congr 1 <;> exact Subsingleton.elim _ _
    simpa only [hord] using horder
  have hproper : IsEmpty (H ≃g G.graph) := by
    refine ⟨fun iso => (ne_of_lt hlt) ?_⟩
    simpa only [Fintype.card_fin] using Fintype.card_congr iso.toEquiv
  have hcol : H.Colorable 6 := by
    obtain ⟨_, hmin⟩ := (C21.Graph.critical_iff_paper2 G).mp hc
    refine hmin H ?_ hproper
    first
    | (repeat' (first
        | assumption
        | exact F
        | exact ψ
        | solve_by_elim [hfn, hfn', hfd, hfc, hlink, hlink']
        | constructor
        | intro)
       done)
    | exact?
  obtain ⟨c⟩ := hcol
  refine ⟨fun i => c (eW i), ?_⟩
  intro a b hab e
  have e' : H.Adj (ψ a) (ψ b) := ⟨fun h => hab (eW.injective h), a, rfl, b, rfl, e⟩
  first | exact c.valid e' | exact c.map_rel e' | exact c.map_rel' e'
private def armSame {V : Type} (K L M : Finset V) (x y : V) : Prop :=
  x = y ∨ (x ∈ K ∧ y ∈ K) ∨ (x ∈ L ∧ y ∈ L) ∨ (x ∈ M ∧ y ∈ M)

private theorem arm_minor_colouring (G : Graph) (K L M : Finset (Fin G.n))
    (hcrit : G.Critical) (hKL : Disjoint K L) (hKM : Disjoint K M)
    (hLM : Disjoint L M)
    (hconn : ∀ S : Finset (Fin G.n), S = K ∨ S = L ∨ S = M →
      ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y)
    {k k' l m : Fin G.n} (hk : k ∈ K) (hk' : k' ∈ K) (hkk' : k ≠ k')
    (hl : l ∈ L) (hm : m ∈ M) :
    ∃ g : Fin G.n → Fin 6,
      (∀ x y, armSame K L M x y → g x = g y) ∧
      ∀ a b x y, armSame K L M a x → armSame K L M b y →
        ¬ armSame K L M x y → G.graph.Adj a b → g x ≠ g y := by
  classical
  let p (x : Fin G.n) := if x ∈ K then k else if x ∈ L then l else if x ∈ M then m else x
  have nKL {x} (hx : x ∈ K) : x ∉ L := fun h => Finset.disjoint_left.mp hKL hx h
  have nKM {x} (hx : x ∈ K) : x ∉ M := fun h => Finset.disjoint_left.mp hKM hx h
  have nLM {x} (hx : x ∈ L) : x ∉ M := fun h => Finset.disjoint_left.mp hLM hx h
  have nLK {x} (hx : x ∈ L) : x ∉ K := fun h => nKL h hx
  have nMK {x} (hx : x ∈ M) : x ∉ K := fun h => nKM h hx
  have nML {x} (hx : x ∈ M) : x ∉ L := fun h => nLM h hx
  have hpK (x) : p x ∈ K ↔ x ∈ K := by
    unfold p
    split_ifs with hxK hxL hxM
    · simp [hk, hxK]
    · simp [nLK hl, hxK]
    · simp [nMK hm, hxK]
    · rfl
  have hpL (x) : p x ∈ L ↔ x ∈ L := by
    unfold p
    split_ifs with hxK hxL hxM
    · simp [nKL hk, nKL hxK]
    · simp [hl, hxL]
    · simp [nML hm, hxL]
    · rfl
  have hpM (x) : p x ∈ M ↔ x ∈ M := by
    unfold p
    split_ifs with hxK hxL hxM
    · simp [nKM hk, nKM hxK]
    · simp [nLM hl, nLM hxL]
    · simp [hm, hxM]
    · rfl
  have hp (x y) : p x = p y ↔ armSame K L M x y := by
    constructor
    · intro e
      have eK : x ∈ K ↔ y ∈ K := by rw [← hpK x, ← hpK y, e]
      have eL : x ∈ L ↔ y ∈ L := by rw [← hpL x, ← hpL y, e]
      have eM : x ∈ M ↔ y ∈ M := by rw [← hpM x, ← hpM y, e]
      by_cases hxK : x ∈ K
      · exact Or.inr (Or.inl ⟨hxK, eK.mp hxK⟩)
      by_cases hxL : x ∈ L
      · exact Or.inr (Or.inr (Or.inl ⟨hxL, eL.mp hxL⟩))
      by_cases hxM : x ∈ M
      · exact Or.inr (Or.inr (Or.inr ⟨hxM, eM.mp hxM⟩))
      have hyK := mt eK.mpr hxK
      have hyL := mt eL.mpr hxL
      have hyM := mt eM.mpr hxM
      refine Or.inl ?_
      simpa [p, hxK, hxL, hxM, hyK, hyL, hyM] using e
    · rintro (e | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
      · rw [e]
      · simp [p, hx, hy]
      · simp [p, nLK hx, nLK hy, hx, hy]
      · simp [p, nMK hx, nMK hy, nML hx, nML hy, hx, hy]
  let W := Set.range p
  letI : Fintype W := Fintype.ofFinite W
  let π (x : Fin G.n) : W := ⟨p x, ⟨x, rfl⟩⟩
  have hπ (x y) : π x = π y ↔ armSame K L M x y :=
    ⟨fun h => (hp x y).mp (congrArg Subtype.val h), fun h => Subtype.ext ((hp x y).mpr h)⟩
  have hsurj : Function.Surjective π := by
    intro w
    obtain ⟨x, hx⟩ := w.property
    exact ⟨x, Subtype.ext hx⟩
  have hmiss : ¬ Function.Surjective (Subtype.val : W → Fin G.n) := by
    intro hs
    obtain ⟨w, hw⟩ := hs k'
    obtain ⟨x, hx⟩ := w.property
    have e : p x = k' := hx.trans hw
    have hxK : x ∈ K := (hpK x).mp (by rw [e]; exact hk')
    exact hkk' (by simpa [p, hxK] using e)
  have horder : Paper2.order W < Paper2.order (Fin G.n) := by
    have hord (X : Type) [Finite X] [Fintype X] : Paper2.order X = Fintype.card X := by
      first
      | exact Nat.card_eq_fintype_card
      | unfold Paper2.order
        congr 1 <;> exact Subsingleton.elim _ _
    rw [hord W, hord (Fin G.n)]
    have hn : Function.Injective (Subtype.val : W → Fin G.n) := Subtype.val_injective
    first
    | exact Fintype.card_lt_of_injective_not_surjective _ hn hmiss
    | exact Fintype.card_lt_of_injective_not_surjective hn hmiss
    | exact?
  have hfib (w : W) : (G.graph.induce (π ⁻¹' {w})).Connected := by
    let F : Set (Fin G.n) := π ⁻¹' {w}
    change (G.graph.induce F).Connected
    have hn : Nonempty F := by
      obtain ⟨x, hx⟩ := hsurj w
      exact ⟨⟨x, hx⟩⟩
    letI : Nonempty F := hn
    have hpre : (G.graph.induce F).Preconnected := by
      intro a b
      have ha : π a.val = w := a.property
      have hb : π b.val = w := b.property
      have path (S : Finset (Fin G.n)) (hs : S = K ∨ S = L ∨ S = M)
          (hsame : ∀ u ∈ S, ∀ v ∈ S, armSame K L M u v)
          (haS : a.val ∈ S) (hbS : b.val ∈ S) :
          Within G.graph (fun z => z ∈ F) a.val b.val :=
        (hconn S hs _ haS _ hbS).mono
          (fun z hz => ((hπ z a.val).mpr (hsame z hz _ haS)).trans ha)
      have q : Within G.graph (fun z => z ∈ F) a.val b.val := by
        rcases (hπ a.val b.val).mp (ha.trans hb.symm) with e | h | h | h
        · rw [← e]
          exact .refl a.property
        · exact path K (Or.inl rfl) (fun _ hu _ hv => Or.inr (Or.inl ⟨hu, hv⟩)) h.1 h.2
        · exact path L (Or.inr (Or.inl rfl))
            (fun _ hu _ hv => Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))) h.1 h.2
        · exact path M (Or.inr (Or.inr rfl))
            (fun _ hu _ hv => Or.inr (Or.inr (Or.inr ⟨hu, hv⟩))) h.1 h.2
      exact arm_within_reachable q
    first
    | exact hpre.connected
    | exact ⟨hpre⟩
    | exact ⟨hpre, hn⟩
    | exact ⟨hn, hpre⟩
    | exact { preconnected := hpre, nonempty := hn }
    | exact hpre
    | (constructor <;> assumption)
    | obtain ⟨a⟩ := hn
      exact ⟨a, hpre a⟩
    | exact?
  obtain ⟨c, hproper⟩ := arm_fibre_colouring G π hsurj hcrit horder hfib
  refine ⟨fun x => c (π x), ?_, ?_⟩
  · intro x y h
    exact congrArg c ((hπ x y).mpr h)
  · intro a b x y ha hb hxy e
    have ea := (hπ a x).mpr ha
    have eb := (hπ b y).mpr hb
    have hne : π a ≠ π b := by
      rw [ea, eb]
      exact fun h => hxy ((hπ x y).mp h)
    simpa only [ea, eb] using hproper a b hne e
theorem spare_arm_partition_transfer : ∀ (G : Graph) (A B T P Q D C₁ C₂ C₃ : Finset (Fin G.n)), G.Critical → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → T.card = 7 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → T = P ∪ Q ∪ D → Disjoint P Q → Disjoint P D → Disjoint Q D → P.card = 2 → Q.card = 2 → D.card = 3 → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → Disjoint C₁ C₂ → Disjoint C₁ C₃ → Disjoint C₂ C₃ → (∀ C : Finset (Fin G.n), C = C₁ ∨ C = C₂ ∨ C = C₃ → C ⊆ A ∧ C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) → (∀ x ∈ P, ∃ v ∈ C₁, G.graph.Adj x v) → (∀ x ∈ Q, ∃ v ∈ C₂, G.graph.Adj x v) → (∀ x ∈ D, ∃ v ∈ C₃, G.graph.Adj x v) → ∀ f : Fin G.n → Fin 6, (∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y) → (∀ x ∈ P, ∀ y ∈ P, f x = f y) → (∀ x ∈ Q, ∀ y ∈ Q, f x = f y) → ∃ g : Fin G.n → Fin 6, (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ ∀ x ∈ T, ∀ y ∈ T, (g x = g y ↔ f x = f y) := by
  classical
  intro G A B T P Q D C₁ C₂ C₃ hc hab ht _ hi htparts hpq hpd hqd hp hq hd
    _ _ h₁₂ h₁₃ h₂₃ hcores hattach₁ hattach₂ hattach₃ f hf hfP hfQ
  have hPT : P ⊆ T := by
    intro x hx
    rw [htparts]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
  have hQT : Q ⊆ T := by
    intro x hx
    rw [htparts]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
  have hDT : D ⊆ T := by
    intro x hx
    rw [htparts]
    exact Finset.mem_union.mpr (Or.inr hx)
  have noTriple (u : Fin G.n → Fin 6)
      (hu : ∀ a ∈ T, ∀ b ∈ T, G.graph.Adj a b → u a ≠ u b)
      {a b c : Fin G.n} (ha : a ∈ T) (hb : b ∈ T) (hc' : c ∈ T)
      (hnab : a ≠ b) (hnac : a ≠ c) (hnbc : b ≠ c)
      (eab : u a = u b) (eac : u a = u c) : False := by
    let I : Finset (Fin G.n) := {a, b, c}
    have hs : I ⊆ T := by
      intro x hx
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with e | e | e
      · exact e.symm ▸ ha
      · exact e.symm ▸ hb
      · exact e.symm ▸ hc'
    have he (x) (hx : x ∈ I) : u x = u a := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with e | e | e
      · rw [e]
      · exact (congrArg u e).trans eab.symm
      · exact (congrArg u e).trans eac.symm
    have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro x hx y hy _ e
      exact hu x (hs hx) y (hs hy) e ((he x hx).trans (he y hy).symm)
    have hle := hi I hs hind
    have heq : I.card = 3 := by simp [I, hnab, hnac, hnbc]
    omega
  have third {a b : Fin G.n} (ha : a ∈ D) (hb : b ∈ D) (hne : a ≠ b) :
      ∃ c ∈ D, c ≠ a ∧ c ≠ b ∧ D = {a, b, c} := by
    have hrest : ∃ c ∈ D, c ≠ a ∧ c ≠ b := by
      by_contra hn
      have hs : D ⊆ ({a, b} : Finset _) := by
        intro x hx
        by_cases ea : x = a
        · simp [ea]
        by_cases eb : x = b
        · simp [eb]
        exact (hn ⟨x, hx, ea, eb⟩).elim
      have hle := Finset.card_le_card hs
      have heq : ({a, b} : Finset _).card = 2 := by simp [hne]
      omega
    obtain ⟨c, hc', hca, hcb⟩ := hrest
    have hs : ({a, b, c} : Finset _) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with e | e | e
      · exact e.symm ▸ ha
      · exact e.symm ▸ hb
      · exact e.symm ▸ hc'
    have heq : ({a, b, c} : Finset _).card = 3 := by simp [hne, hca.symm, hcb.symm]
    exact ⟨c, hc', hca, hcb, (Finset.eq_of_subset_of_card_le hs (by omega)).symm⟩
  obtain ⟨R, hRD, hfR, hfDR, hAdjDR⟩ :
      ∃ R : Finset (Fin G.n), R ⊆ D ∧
        (∀ x ∈ R, ∀ y ∈ R, f x = f y) ∧
        (∀ x ∈ D, x ∉ R → ∀ y ∈ R, f x ≠ f y) ∧
        (∀ x ∈ D, x ∉ R → ∀ y ∈ D, y ∉ R → x ≠ y → G.graph.Adj x y) := by
    by_cases hinj : ∀ x ∈ D, ∀ y ∈ D, f x = f y → x = y
    · have hedge : ∃ a ∈ D, ∃ b ∈ D, G.graph.Adj a b := by
        by_contra hn
        have hID : G.graph.IsIndepSet (↑D : Set (Fin G.n)) := by
          intro a ha b hb _ e
          exact hn ⟨a, ha, b, hb, e⟩
        have hle := hi D hDT hID
        omega
      obtain ⟨a, ha, b, hb, e⟩ := hedge
      obtain ⟨c, hcd, _, _, heq⟩ := third ha hb e.ne
      have hsub : ({c} : Finset _) ⊆ D := by
        intro x hx
        rwa [Finset.mem_singleton.mp hx]
      refine ⟨{c}, hsub, ?_, ?_, ?_⟩
      · intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      · intro x hx hnx y hy ef
        exact hnx ((hinj x hx y (hsub hy) ef).symm ▸ hy)
      · have outside (x) (hx : x ∈ D) (hnx : x ∉ ({c} : Finset _)) :
            x = a ∨ x = b := by
          rw [heq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_singleton] at hnx
          tauto
        intro x hx hnx y hy hny hne
        rcases outside x hx hnx with ex | ex <;> rcases outside y hy hny with ey | ey
        · exact (hne (ex.trans ey.symm)).elim
        · rw [ex, ey]
          exact e
        · rw [ex, ey]
          exact e.symm
        · exact (hne (ex.trans ey.symm)).elim
    · push_neg at hinj
      obtain ⟨a, ha, b, hb, ef, hne⟩ := hinj
      obtain ⟨c, _, _, _, heq⟩ := third ha hb hne
      have hsub : ({a, b} : Finset _) ⊆ D := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with e | e
        · exact e.symm ▸ ha
        · exact e.symm ▸ hb
      have hconst (y) (hy : y ∈ ({a, b} : Finset _)) : f y = f a := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with e | e
        · rw [e]
        · rw [e, ef]
      refine ⟨{a, b}, hsub, fun x hx y hy => (hconst x hx).trans (hconst y hy).symm, ?_, ?_⟩
      · intro x hx hnx y hy exy
        have hax : a ≠ x := fun e => hnx (by rw [← e]; simp)
        have hbx : b ≠ x := fun e => hnx (by rw [← e]; simp)
        exact noTriple f hf (hDT ha) (hDT hb) (hDT hx) hne hax hbx ef
          (exy.trans (hconst y hy)).symm
      · have outside (x) (hx : x ∈ D) (hnx : x ∉ ({a, b} : Finset _)) : x = c := by
          rw [heq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hnx
          tauto
        intro x hx hnx y hy hny hxy
        exact (hxy ((outside x hx hnx).trans (outside y hy hny).symm)).elim
  obtain ⟨hCA₁, _, hcon₁⟩ := hcores C₁ (Or.inl rfl)
  obtain ⟨hCA₂, hne₂, hcon₂⟩ := hcores C₂ (Or.inr (Or.inl rfl))
  obtain ⟨hCA₃, hne₃, hcon₃⟩ := hcores C₃ (Or.inr (Or.inr rfl))
  let K := C₁ ∪ P
  let L := C₂ ∪ Q
  let M := C₃ ∪ R
  have unionDisj {X Y U V : Finset (Fin G.n)} (hXY : Disjoint X Y)
      (hUV : Disjoint U V) (hXA : X ⊆ A) (hYA : Y ⊆ A) (hUT : U ⊆ T) (hVT : V ⊆ T) :
      Disjoint (X ∪ U) (Y ∪ V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.disjoint_left.mp hXY hx hy
    · exact ((ht x).mp (hVT hy)).1 (hXA hx)
    · exact ((ht x).mp (hUT hx)).1 (hYA hy)
    · exact Finset.disjoint_left.mp hUV hx hy
  have hRT : R ⊆ T := fun _ hx => hDT (hRD hx)
  have hdPR : Disjoint P R :=
    Finset.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp hpd hx (hRD hy))
  have hdQR : Disjoint Q R :=
    Finset.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp hqd hx (hRD hy))
  have pair (S : Finset (Fin G.n)) (hs : S.card = 2) :
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
    by_contra hn
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hsub : S ⊆ {a} := by
      intro b hb
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact hn ⟨b, hb, a, ha, hne⟩
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨k, hk, k', hk', hkk'⟩ := pair P hp
  obtain ⟨l, hl⟩ := hne₂
  obtain ⟨m, hm⟩ := hne₃
  have hconn (S : Finset (Fin G.n)) (hs : S = K ∨ S = L ∨ S = M) :
      ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y := by
    rcases hs with e | e | e
    · rw [e]
      exact arm_union_within hcon₁ hattach₁
    · rw [e]
      exact arm_union_within hcon₂ hattach₂
    · rw [e]
      exact arm_union_within hcon₃ (fun x hx => hattach₃ x (hRD hx))
  have hkK : k ∈ K := Finset.mem_union.mpr (Or.inr hk)
  have hk'K : k' ∈ K := Finset.mem_union.mpr (Or.inr hk')
  have hlL : l ∈ L := Finset.mem_union.mpr (Or.inl hl)
  have hmM : m ∈ M := Finset.mem_union.mpr (Or.inl hm)
  obtain ⟨g, hgEq, hgEdge⟩ := arm_minor_colouring G K L M hc
    (unionDisj h₁₂ hpq hCA₁ hCA₂ hPT hQT)
    (unionDisj h₁₃ hdPR hCA₁ hCA₃ hPT hRT)
    (unionDisj h₂₃ hdQR hCA₂ hCA₃ hQT hRT) hconn hkK hk'K hkk' hlL hmM
  have out {C S : Finset (Fin G.n)} (hCA : C ⊆ A)
      {x} (hx : x ∈ B ∪ T) (hxs : x ∈ C ∪ S) : x ∈ S := by
    rcases Finset.mem_union.mp hxs with hxc | hxs
    · rcases Finset.mem_union.mp hx with hxb | hxt
      · exact (Finset.disjoint_left.mp hab.1 (hCA hxc) hxb).elim
      · exact (((ht x).mp hxt).1 (hCA hxc)).elim
    · exact hxs
  have hproper : ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → g x ≠ g y := by
    intro x hx y hy e
    refine hgEdge x y x y (Or.inl rfl) (Or.inl rfl) ?_ e
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact e.ne h
    · have hxP := out hCA₁ hx h₁
      have hyP := out hCA₁ hy h₂
      exact hf x (hPT hxP) y (hPT hyP) e (hfP x hxP y hyP)
    · have hxQ := out hCA₂ hx h₁
      have hyQ := out hCA₂ hy h₂
      exact hf x (hQT hxQ) y (hQT hyQ) e (hfQ x hxQ y hyQ)
    · have hxR := out hCA₃ hx h₁
      have hyR := out hCA₃ hy h₂
      exact hf x (hRT hxR) y (hRT hyR) e (hfR x hxR y hyR)
  have gp (x) (hx : x ∈ P) (y) (hy : y ∈ P) : g x = g y :=
    hgEq x y (Or.inr (Or.inl ⟨Finset.mem_union.mpr (Or.inr hx), Finset.mem_union.mpr (Or.inr hy)⟩))
  have gq (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) : g x = g y :=
    hgEq x y (Or.inr (Or.inr (Or.inl
      ⟨Finset.mem_union.mpr (Or.inr hx), Finset.mem_union.mpr (Or.inr hy)⟩)))
  have gr (x) (hx : x ∈ M) (y) (hy : y ∈ M) : armSame K L M x y :=
    Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
  have outside (x) (hx : x ∈ D) (hn : x ∉ R) (y) (hne : x ≠ y) :
      ¬ armSame K L M x y := by
    have hx' : x ∈ B ∪ T := Finset.mem_union.mpr (Or.inr (hDT hx))
    rintro (e | ⟨hxK, _⟩ | ⟨hxL, _⟩ | ⟨hxM, _⟩)
    · exact hne e
    · exact Finset.disjoint_left.mp hpd (out hCA₁ hx' hxK) hx
    · exact Finset.disjoint_left.mp hqd (out hCA₂ hx' hxL) hx
    · exact hn (out hCA₃ hx' hxM)
  have gDR (x) (hx : x ∈ D) (hn : x ∉ R) (y) (hy : y ∈ R) : g x ≠ g y := by
    obtain ⟨v, hv, e⟩ := hattach₃ x hx
    exact hgEdge x v x y (Or.inl rfl)
      (gr v (Finset.mem_union.mpr (Or.inl hv)) y (Finset.mem_union.mpr (Or.inr hy)))
      (outside x hx hn y (fun h => hn (h.symm ▸ hy))) e
  have matchD (x) (hx : x ∈ D) (y) (hy : y ∈ D) : g x = g y ↔ f x = f y := by
    by_cases hxr : x ∈ R
    · by_cases hyr : y ∈ R
      · exact iff_of_true
          (hgEq x y (gr x (Finset.mem_union.mpr (Or.inr hxr))
            y (Finset.mem_union.mpr (Or.inr hyr)))) (hfR x hxr y hyr)
      · exact iff_of_false (gDR y hy hyr x hxr).symm (hfDR y hy hyr x hxr).symm
    · by_cases hyr : y ∈ R
      · exact iff_of_false (gDR x hx hxr y hyr) (hfDR x hx hxr y hyr)
      · by_cases e : x = y
        · simp [e]
        · have ed := hAdjDR x hx hxr y hy hyr e
          exact iff_of_false
            (hgEdge x y x y (Or.inl rfl) (Or.inl rfl) (outside x hx hxr y e) ed)
            (hf x (hDT hx) y (hDT hy) ed)
  have exactPair (u : Fin G.n → Fin 6)
      (hu : ∀ a ∈ T, ∀ b ∈ T, G.graph.Adj a b → u a ≠ u b)
      (S : Finset (Fin G.n)) (hs : S.card = 2) (hsT : S ⊆ T)
      (hconst : ∀ a ∈ S, ∀ b ∈ S, u a = u b)
      (x) (hx : x ∈ S) (y) (hy : y ∈ T) (hny : y ∉ S) : u x ≠ u y := by
    obtain ⟨a, ha, b, hb, hne⟩ := pair S hs
    intro e
    exact noTriple u hu (hsT ha) (hsT hb) hy hne
      (fun h => hny (h ▸ ha)) (fun h => hny (h ▸ hb))
      (hconst a ha b hb) ((hconst a ha x hx).trans e)
  have hgt (x) (hx : x ∈ T) (y) (hy : y ∈ T) (e : G.graph.Adj x y) : g x ≠ g y :=
    hproper x (Finset.mem_union.mpr (Or.inr hx)) y (Finset.mem_union.mpr (Or.inr hy)) e
  have memD {x} (hx : x ∈ T) (hnP : x ∉ P) (hnQ : x ∉ Q) : x ∈ D := by
    rw [htparts] at hx
    simpa [Finset.mem_union, hnP, hnQ] using hx
  refine ⟨g, hproper, ?_⟩
  intro x hx y hy
  by_cases hxP : x ∈ P
  · by_cases hyP : y ∈ P
    · exact iff_of_true (gp x hxP y hyP) (hfP x hxP y hyP)
    · exact iff_of_false (exactPair g hgt P hp hPT gp x hxP y hy hyP)
        (exactPair f hf P hp hPT hfP x hxP y hy hyP)
  by_cases hyP : y ∈ P
  · exact iff_of_false (exactPair g hgt P hp hPT gp y hyP x hx hxP).symm
      (exactPair f hf P hp hPT hfP y hyP x hx hxP).symm
  by_cases hxQ : x ∈ Q
  · by_cases hyQ : y ∈ Q
    · exact iff_of_true (gq x hxQ y hyQ) (hfQ x hxQ y hyQ)
    · exact iff_of_false (exactPair g hgt Q hq hQT gq x hxQ y hy hyQ)
        (exactPair f hf Q hq hQT hfQ x hxQ y hy hyQ)
  by_cases hyQ : y ∈ Q
  · exact iff_of_false (exactPair g hgt Q hq hQT gq y hyQ x hx hxQ).symm
      (exactPair f hf Q hq hQT hfQ y hyQ x hx hxQ).symm
  exact matchD x (memD hx hxP hxQ) y (memD hy hyP hyQ)

end PaperFour.SpareArmPartitionTransfer

#print axioms PaperFour.SpareArmPartitionTransfer.spare_arm_partition_transfer
