import PaperFour.CliqueDiskFailureCapFromCommonRim
import PaperFour.SideDegrees
import PaperFour.BagModel

namespace PaperFour.CliqueCoreConeEdgeBudgetBoundsFailures
open C21 C21.Graph Finset
open scoped Classical
private theorem cone_budget_pair_eq {X : Type*} {x y u v : X} :
    s(x, y) = s(u, v) ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  first
  | apply Sym2.eq_iff
  | rw [Sym2.eq, Sym2.rel_iff] <;> tauto
  | exact?

private theorem cone_budget_sym2_ind {X : Type*} {p : Sym2 X → Prop}
    (e : Sym2 X) (h : ∀ x y, p s(x, y)) : p e := by
  first
  | exact Sym2.inductionOn e h
  | exact Sym2.ind h e
  | exact Quot.inductionOn e (fun q => h q.1 q.2)

private theorem cone_budget_edge_mem {X : Type*} [Fintype X]
    (Q : SimpleGraph X) (x y : X) : s(x, y) ∈ Q.edgeFinset ↔ Q.Adj x y := by
  rw [SimpleGraph.mem_edgeFinset]
  rfl

private theorem cone_budget_insert_card {X : Type*} [DecidableEq X]
    {A : Finset X} {x : X} (h : x ∉ A) : (insert x A).card = A.card + 1 := by
  first
  | exact Finset.card_insert_of_notMem h
  | exact Finset.card_insert_of_not_mem h
  | exact?

private def cone_budget_edge_embedding {X Y : Type*} (f : X ↪ Y) : Sym2 X ↪ Sym2 Y :=
  ⟨Sym2.map f, by
    intro e d
    refine cone_budget_sym2_ind
      (p := fun e' => Sym2.map f e' = Sym2.map f d → e' = d) e ?_
    intro x y
    refine cone_budget_sym2_ind
      (p := fun d' => Sym2.map f s(x, y) = Sym2.map f d' → s(x, y) = d') d ?_
    intro u v h
    change s(f x, f y) = s(f u, f v) at h
    rcases cone_budget_pair_eq.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact cone_budget_pair_eq.mpr (Or.inl ⟨f.injective hx, f.injective hy⟩)
    · exact cone_budget_pair_eq.mpr (Or.inr ⟨f.injective hx, f.injective hy⟩)⟩
private theorem cone_budget_connected_edges {X : Type*} [Fintype X]
    (J : SimpleGraph X) (U : Finset X) (a : X) (ha : a ∈ U)
    (hconn : ∀ x ∈ U, ∀ y ∈ U, Within J (fun z => z ∈ U) x y) :
    U.card ≤ J.edgeFinset.card + 1 := by
  classical
  have cross (A : Finset X) {x y : X} (p : Within J (fun z => z ∈ U) x y) :
      x ∈ A → y ∉ A → ∃ u ∈ A, ∃ v ∈ U, v ∉ A ∧ J.Adj u v := by
    induction p with
    | refl _ =>
        intro hx hy
        exact (hy hx).elim
    | step q adj hz ih =>
        intro hx hz'
        by_contra hn
        have hy := not_not.mp (fun h => hn (ih hx h))
        exact hn ⟨_, hy, _, hz, hz', adj⟩
  have grow : ∀ n : ℕ, ∀ D : Finset (Sym2 X), D.card = n →
      ∀ A : Finset X, A ⊆ U → A.Nonempty →
        (∀ x y, J.Adj x y → (x ∉ A ∨ y ∉ A) → s(x, y) ∈ D) →
        U.card ≤ A.card + D.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro D hD A hAU hA hcover
        by_cases hUA : U ⊆ A
        · have hle := Finset.card_le_card hUA
          omega
        have hout : ∃ y ∈ U, y ∉ A := by
          by_contra hn
          apply hUA
          intro y hy
          by_contra hy'
          exact hn ⟨y, hy, hy'⟩
        obtain ⟨x, hx⟩ := hA
        obtain ⟨y, hy, hy'⟩ := hout
        obtain ⟨u, hu, v, hv, hv', huv⟩ :=
          cross A (hconn x (hAU hx) y hy) hx hy'
        have he := hcover u v huv (Or.inr hv')
        have hpos : 0 < D.card := Finset.card_pos.mpr ⟨_, he⟩
        have hErase := Finset.card_erase_of_mem he
        have hlt : (D.erase s(u, v)).card < n := by omega
        have hsub : insert v A ⊆ U := by
          intro t ht
          rcases Finset.mem_insert.mp ht with ht | ht
          · simpa only [ht] using hv
          · exact hAU ht
        have hcover' (i j : X) (hij : J.Adj i j)
            (hnot : i ∉ insert v A ∨ j ∉ insert v A) :
            s(i, j) ∈ D.erase s(u, v) := by
          apply Finset.mem_erase.mpr
          refine ⟨?_, hcover i j hij (hnot.imp
            (fun h hi => h (Finset.mem_insert_of_mem hi))
            (fun h hj => h (Finset.mem_insert_of_mem hj)))⟩
          intro heq
          rcases cone_budget_pair_eq.mp heq with ⟨hi, hj⟩ | ⟨hi, hj⟩
          all_goals
            rw [hi, hj] at hnot
            simp [hu] at hnot
        have hnext := ih _ hlt (D.erase s(u, v)) rfl (insert v A) hsub
          ⟨v, Finset.mem_insert_self _ _⟩ hcover'
        rw [cone_budget_insert_card hv'] at hnext
        omega
  have hsub : ({a} : Finset X) ⊆ U := by
    intro x hx
    have hxa := Finset.mem_singleton.mp hx
    simpa only [hxa] using ha
  have h := grow J.edgeFinset.card J.edgeFinset rfl {a} hsub
    ⟨a, Finset.mem_singleton_self a⟩
    (fun x y h _ => (cone_budget_edge_mem J x y).mpr h)
  simpa only [Finset.card_singleton, Nat.add_comm] using h
private theorem cone_budget_count {X : Type} [Fintype X]
    (J : SimpleGraph X) (U S : Finset X) (H : SimpleGraph (Option X))
    (hSU : S ⊆ U) (hends : ∀ x y, J.Adj x y → x ∈ U ∧ y ∈ U)
    (hold : ∀ x y, J.Adj x y → H.Adj (some x) (some y))
    (hnew : ∀ x ∈ S, H.Adj none (some x))
    (hEuler : ∀ Q : SimpleGraph (Option (↥U)), (Q ↪g H) →
      Q.edgeFinset.card + 6 ≤ 3 * (U.card + 1)) :
    J.edgeFinset.card + S.card + 6 ≤ 3 * (U.card + 1) := by
  classical
  let ι : Option (↥U) ↪ Option X :=
    ⟨Option.map Subtype.val, by
      intro x y h
      cases x with
      | none =>
          cases y with
          | none => rfl
          | some y =>
              change (none : Option X) = some y.val at h
              cases h
      | some x =>
          cases y with
          | none =>
              change some x.val = (none : Option X) at h
              cases h
          | some y =>
              change some x.val = some y.val at h
              exact congrArg some (Subtype.ext (Option.some.inj h))⟩
  let Q : SimpleGraph (Option (↥U)) := H.comap ι
  have emb : Q ↪g H := ⟨ι, by intros; rfl⟩
  let ψ := cone_budget_edge_embedding ι
  let η : X ↪ Option X := ⟨some, by
    intro x y h
    exact Option.some.inj h⟩
  let φ := cone_budget_edge_embedding η
  let σ : X ↪ Sym2 (Option X) :=
    ⟨fun x => s(none, some x), by
      intro x y h
      change s((none : Option X), some x) = s(none, some y) at h
      simpa using (cone_budget_pair_eq.mp h)⟩
  let D := J.edgeFinset.map φ
  let T := S.map σ
  let R := Q.edgeFinset.map ψ
  have hDR : D ⊆ R := by
    have aux (w : Sym2 X) : w ∈ J.edgeFinset → φ w ∈ R := by
      refine cone_budget_sym2_ind (p := fun w => w ∈ J.edgeFinset → φ w ∈ R) w ?_
      intro x y hw
      have hxy := (cone_budget_edge_mem J x y).mp hw
      obtain ⟨hx, hy⟩ := hends x y hxy
      refine Finset.mem_map.mpr ⟨s(some ⟨x, hx⟩, some ⟨y, hy⟩), ?_, rfl⟩
      apply (cone_budget_edge_mem Q _ _).mpr
      exact hold x y hxy
    intro w hw
    change w ∈ J.edgeFinset.map φ at hw
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp hw
    rw [← hzw]
    exact aux z hz
  have hTR : T ⊆ R := by
    intro w hw
    change w ∈ S.map σ at hw
    obtain ⟨x, hx, hxw⟩ := Finset.mem_map.mp hw
    refine Finset.mem_map.mpr ⟨s(none, some ⟨x, hSU hx⟩), ?_, ?_⟩
    · apply (cone_budget_edge_mem Q _ _).mpr
      exact hnew x hx
    · exact hxw
  have hDT : Disjoint D T := by
    apply Finset.disjoint_left.mpr
    intro w hw ht
    change w ∈ J.edgeFinset.map φ at hw
    change w ∈ S.map σ at ht
    obtain ⟨z, _, hzw⟩ := Finset.mem_map.mp hw
    obtain ⟨x, _, hxw⟩ := Finset.mem_map.mp ht
    have aux (e : Sym2 X) : φ e ≠ σ x := by
      refine cone_budget_sym2_ind (p := fun e => φ e ≠ σ x) e ?_
      intro y v he
      change s(some y, some v) = s(none, some x) at he
      simp [cone_budget_pair_eq] at he
    exact aux z (hzw.trans hxw.symm)
  have hcard := Finset.card_le_card (Finset.union_subset hDR hTR)
  rw [Finset.card_union_of_disjoint hDT] at hcard
  have hcount : J.edgeFinset.card + S.card ≤ Q.edgeFinset.card := by
    simpa only [D, T, R, Finset.card_map] using hcard
  have hbound : Q.edgeFinset.card + 6 ≤ 3 * (U.card + 1) := by
    first
    | exact hEuler Q emb
    | convert hEuler Q emb using 1 <;> congr 3 <;> exact Subsingleton.elim _ _
  exact (Nat.add_le_add_right hcount 6).trans hbound
private theorem cone_budget_minor_lift {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z]
    {A : SimpleGraph X} {Q : SimpleGraph Y} {H : SimpleGraph Z}
    (e : Q ↪g H) (h : C21.IsMinor A Q) : C21.IsMinor A H := by
  have adj {x y : Y} (hxy : Q.Adj x y) : H.Adj (e x) (e y) := by
    first
    | exact e.map_rel hxy
    | exact (e.map_rel_iff).2 hxy
    | exact (e.map_rel_iff').2 hxy
  let image (B : Y → Prop) (z : Z) : Prop := ∃ y, B y ∧ e y = z
  have path (B : Y → Prop) {x y : Y} (p : C21.Within Q B x y) :
      C21.Within H (image B) (e x) (e y) := by
    induction p with
    | refl hx => exact .refl ⟨_, hx, rfl⟩
    | step q hxy hy ih => exact .step ih (adj hxy) ⟨_, hy, rfl⟩
  unfold C21.IsMinor at h ⊢
  obtain ⟨B, hnonempty, hdisjoint, hconn, hedges⟩ := h
  refine ⟨fun i => image (B i), ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := hnonempty i
    exact ⟨e x, x, hx, rfl⟩
  · intro i j z hi hj
    obtain ⟨x, hx, hxz⟩ := hi
    obtain ⟨y, hy, hyz⟩ := hj
    have hxy : x = y := e.injective (hxz.trans hyz.symm)
    rw [← hxy] at hy
    exact hdisjoint hx hy
  · intro i z w hz hw
    obtain ⟨x, hx, hxz⟩ := hz
    obtain ⟨y, hy, hyw⟩ := hw
    rw [← hxz, ← hyw]
    exact path (B i) (hconn hx hy)
  · intro i j hij
    obtain ⟨x, y, hx, hy, hxy⟩ := hedges hij
    exact ⟨e x, e y, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, adj hxy⟩
private theorem cone_budget_fromRel {X : Type*} {r : X → X → Prop} {x y : X}
    (hne : x ≠ y) (h : r x y) : (SimpleGraph.fromRel r).Adj x y := by
  first
  | exact ⟨hne, Or.inl h⟩
  | exact ⟨Or.inl h, hne⟩
  | simp [SimpleGraph.fromRel, hne, hne.symm, h]

theorem clique_core_cone_edge_budget_bounds_failures : ∀ (G : Graph) (E W F L : Finset (Fin G.n)) (a b c : Fin G.n) (J : SimpleGraph (Fin G.n)), KConnected 7 G → ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph → [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; Disjoint E C → G.boundary E = W ∪ C → W.card = 4 → (∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v) → F ⊆ W → L ⊆ E → (∀ t ∈ C, 2 ≤ (E ∩ G.neighbours t).card) → (∀ v ∈ E, ∀ x ∈ F, G.graph.Adj v x → v ∈ L) → (∀ u v : Fin G.n, J.Adj u v ↔ u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))) → (∀ u ∈ U, ∀ v ∈ U, Within J (fun z => z ∈ U) u v) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun u v : Fin 6 => u.val < 3 ∧ 3 ≤ v.val); let planar := fun (Z : Type) (H : SimpleGraph Z) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) H ∧ ¬ C21.IsMinor K33 H; let S := insert a (insert b L); let H := SimpleGraph.fromRel (fun u v : Option (Fin G.n) => (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ J.Adj y z) ∨ (u = none ∧ ∃ y ∈ S, v = some y)); planar (Option (Fin G.n)) H → (∀ (V : Finset (Fin G.n)) (K : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option (↥V)) K → K.edgeFinset.card + 6 ≤ 3 * (V.card + 1)) → F.card ≤ 2 := by
  classical
  intro G E W F L a b c J hK hminor hnodup C U hEC hbd hW hclique hF hL
    htwo hfail hJ hconn K33 planar S H hplan hEuler
  have hne : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    simp [List.nodup_cons] at hnodup
    tauto
  obtain ⟨hab, hac, hbc⟩ := hne
  have ha : a ∈ C := by simp [C]
  have hb : b ∈ C := by simp [C]
  have hc : c ∈ C := by simp [C]
  have haU : a ∈ U := Finset.mem_union.mpr (Or.inr ha)
  have hbU : b ∈ U := Finset.mem_union.mpr (Or.inr hb)
  have hcU : c ∈ U := Finset.mem_union.mpr (Or.inr hc)
  have hna : a ∉ E := fun h => Finset.disjoint_left.mp hEC h ha
  have hnb : b ∉ E := fun h => Finset.disjoint_left.mp hEC h hb
  have hC : C.card = 3 := by
    have h₁ : a ∉ ({b, c} : Finset (Fin G.n)) := by simp [hab, hac]
    have h₂ : b ∉ ({c} : Finset (Fin G.n)) := by simp [hbc]
    change (insert a (insert b {c}) : Finset (Fin G.n)).card = 3
    rw [cone_budget_insert_card h₁, cone_budget_insert_card h₂, Finset.card_singleton]
  have hU : U.card = E.card + 3 := by
    change (E ∪ C).card = E.card + 3
    rw [Finset.card_union_of_disjoint hEC, hC]
  have hS : S.card = L.card + 2 := by
    have h₁ : a ∉ L := fun h => hna (hL h)
    have h₂ : b ∉ L := fun h => hnb (hL h)
    have h₃ : a ∉ insert b L := by simp [hab, h₁]
    change (insert a (insert b L)).card = L.card + 2
    rw [cone_budget_insert_card h₃, cone_budget_insert_card h₂] <;> omega
  have hSU : S ⊆ U := by
    intro x hx
    change x ∈ insert a (insert b L) at hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · simpa only [hx] using haU
    · rcases Finset.mem_insert.mp hx with hx | hx
      · simpa only [hx] using hbU
      · exact Finset.mem_union.mpr (Or.inl (hL hx))
  let r (u v : Option (Fin G.n)) : Prop :=
    (∃ y z : Fin G.n, u = some y ∧ v = some z ∧ J.Adj y z) ∨
      (u = none ∧ ∃ y ∈ S, v = some y)
  have hRel : H = SimpleGraph.fromRel r := rfl
  have hcone : J.edgeFinset.card + S.card + 6 ≤ 3 * (U.card + 1) := by
    apply cone_budget_count J U S H hSU
    · intro x y h
      exact ⟨((hJ x y).mp h).1, ((hJ x y).mp h).2.1⟩
    · intro x y h
      rw [hRel]
      exact cone_budget_fromRel (r := r) (fun he => h.ne (Option.some.inj he))
        (Or.inl ⟨x, y, rfl, rfl, h⟩)
    · intro x hx
      rw [hRel]
      exact cone_budget_fromRel (r := r) (by simp) (Or.inr ⟨rfl, x, hx, rfl⟩)
    · intro Q emb
      have hp : planar (Option (↥U)) Q :=
        ⟨fun h => hplan.1 (cone_budget_minor_lift emb h),
          fun h => hplan.2 (cone_budget_minor_lift emb h)⟩
      have h := hEuler U Q (by omega) hp
      first
      | exact h
      | convert h using 1 <;> congr 3 <;> exact Subsingleton.elim _ _
  have hconnCard : U.card ≤ J.edgeFinset.card + 1 :=
    cone_budget_connected_edges J U a haU hconn
  have hjab : J.Adj a b := (hJ a b).mpr ⟨haU, hbU, Or.inr ⟨ha, hb, hab⟩⟩
  have habEdge := (cone_budget_edge_mem J a b).mpr hjab
  let R (x y : Fin G.n) : Prop := J.Adj x y ∧ s(x, y) ≠ s(a, b)
  have hsymm : Symmetric R := by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    intro he
    have hswap : s(x, y) = s(y, x) := cone_budget_pair_eq.mpr (Or.inr ⟨rfl, rfl⟩)
    exact h.2 (hswap.trans he)
  have hirrefl : ∀ x : Fin G.n, ¬ R x x := by
    intro x h
    exact h.1.ne rfl
  let P : SimpleGraph (Fin G.n) :=
    { Adj := R
      symm := by first | exact hsymm | exact ⟨hsymm⟩
      loopless := by first | exact hirrefl | exact ⟨hirrefl⟩ }
  letI : DecidableRel P.Adj := fun x y => Classical.propDecidable (P.Adj x y)
  have hPE : P.edgeFinset = J.edgeFinset.erase s(a, b) := by
    apply Finset.ext
    intro e
    refine cone_budget_sym2_ind
      (p := fun e => e ∈ P.edgeFinset ↔ e ∈ J.edgeFinset.erase s(a, b)) e ?_
    intro x y
    rw [cone_budget_edge_mem P x y, Finset.mem_erase, cone_budget_edge_mem J x y]
    change (J.Adj x y ∧ s(x, y) ≠ s(a, b)) ↔
      s(x, y) ≠ s(a, b) ∧ J.Adj x y
    exact and_comm
  have hCard : P.edgeFinset.card + 1 = J.edgeFinset.card := by
    have hpos : 0 < J.edgeFinset.card := Finset.card_pos.mpr ⟨_, habEdge⟩
    rw [hPE, Finset.card_erase_of_mem habEdge]
    omega
  have hPends (x y : Fin G.n) (h : P.Adj x y) : x ∈ U ∧ y ∈ U :=
    ⟨((hJ x y).mp h.1).1, ((hJ x y).mp h.1).2.1⟩
  have hPinside : ∀ x ∈ E, ∀ y ∈ U, P.Adj x y ↔ G.graph.Adj x y := by
    intro x hx y hy
    have hxU : x ∈ U := Finset.mem_union.mpr (Or.inl hx)
    constructor
    · intro h
      rcases ((hJ x y).mp h.1).2.2 with hG | hC'
      · exact hG.2
      · exact (Finset.disjoint_left.mp hEC hx hC'.1).elim
    · intro h
      refine ⟨(hJ x y).mpr ⟨hxU, hy, Or.inl ⟨Or.inl hx, h⟩⟩, ?_⟩
      intro he
      rcases cone_budget_pair_eq.mp he with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he] at hx
        exact hna hx
      · rw [he] at hx
        exact hnb hx
  have hnab : ¬ P.Adj a b := fun h => h.2 rfl
  have hpac : P.Adj a c := by
    refine ⟨(hJ a c).mpr ⟨haU, hcU, Or.inr ⟨ha, hc, hac⟩⟩, ?_⟩
    intro he
    rcases cone_budget_pair_eq.mp he with ⟨_, he⟩ | ⟨he, _⟩
    · exact hbc he.symm
    · exact hab he
  have hpbc : P.Adj b c := by
    refine ⟨(hJ b c).mpr ⟨hbU, hcU, Or.inr ⟨hb, hc, hbc⟩⟩, ?_⟩
    intro he
    rcases cone_budget_pair_eq.mp he with ⟨he, _⟩ | ⟨_, he⟩
    · exact hab he.symm
    · exact hac he.symm
  have hsmall : P.edgeFinset.card + L.card ≤ 3 * E.card + 3 := by omega
  have hlarge : U.card ≤ P.edgeFinset.card + 2 := by omega
  let f := P.edgeFinset.card + 2 - U.card
  have hf : P.edgeFinset.card + 2 = E.card + 3 + f := by
    dsimp only [f]
    omega
  have hdart : 3 * f + L.card ≤ 2 * P.edgeFinset.card := by omega
  exact CliqueDiskFailureCapFromCommonRim.clique_disk_failure_cap_from_common_rim
    G E W F L a b c P f hK hminor hnodup hbd hW hclique hF hL htwo hfail
    hPends hPinside hnab hpac hpbc hf hdart

end PaperFour.CliqueCoreConeEdgeBudgetBoundsFailures

#print axioms PaperFour.CliqueCoreConeEdgeBudgetBoundsFailures.clique_core_cone_edge_budget_bounds_failures
