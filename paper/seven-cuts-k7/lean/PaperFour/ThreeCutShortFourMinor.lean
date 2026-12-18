import PaperFour.Cuts
import PaperFour.SideComponent
import PaperFour.JoinSeven
import PaperFour.RootSupport

namespace PaperFour.ThreeCutShortFourMinor
open C21 C21.Graph Finset
open scoped Classical
private theorem short_boundary_mem (G : Graph) (A : Finset (Fin G.n)) (x : Fin G.n) :
    x ∈ G.boundary A ↔ x ∉ A ∧ ∃ y ∈ A, G.graph.Adj y x := by
  classical
  have hs : ∀ y : Fin G.n, G.graph.Adj x y ↔ G.graph.Adj y x :=
    fun _ => ⟨fun h => h.symm, fun h => h.symm⟩
  first
  | exact mem_vertexBoundary G.graph A x
  | exact?
  | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
      Finset.nonempty_def, and_comm, and_left_comm] <;> aesop
  | simp [C21.Graph.boundary, C21.Graph.neighbours, Finset.nonempty_def, hs,
      and_comm, and_left_comm] <;> aesop

private theorem short_full_components (G : Graph) (T : Finset (Fin G.n))
    (a b : Fin G.n) (hk : KConnected 7 G) (hT : T.card = 7)
    (ha : a ∉ T) (hb : b ∉ T)
    (hab : ¬ Within G.graph (fun z => z ∉ T) a b) :
    ∀ d ∉ T, ∃ A : Finset (Fin G.n),
      (∀ x, x ∈ A ↔ Within G.graph (fun z => z ∉ T) d x) ∧
      G.boundary A = T := by
  classical
  let A := Finset.univ.filter (fun x => Within G.graph (fun z => z ∉ T) a x)
  have hA (x : Fin G.n) : x ∈ A ↔ Within G.graph (fun z => z ∉ T) a x := by
    simp [A]
  have hcut : Cut G T := by
    refine ⟨A, ⟨a, (hA a).2 (.refl ha)⟩, Finset.disjoint_left.mpr ?_, ?_,
      b, fun h => hab ((hA b).1 h), hb⟩
    · intro x hx ht
      exact ((hA x).1 hx).finish ht
    · intro x hx
      by_contra ht
      obtain ⟨hxa, y, hy, hyx⟩ := (short_boundary_mem G A x).1 hx
      exact hxa ((hA x).2 (.step ((hA y).1 hy) hyx ht))
  apply Cuts.full_boundary G T hcut
  intro U hUT hU
  obtain ⟨S, hS, _, hbd, d, hdS, hdU⟩ := hU
  have hsep : G.Separated S ({d} : Finset (Fin G.n)) := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx hxd
      have e : x = d := by simpa using hxd
      exact hdS (e ▸ hx)
    · intro x hx y hy hxy
      have e : y = d := by simpa using hy
      have hyn : y ∉ S := by simpa [e] using hdS
      have hyu : y ∈ U := hbd ((short_boundary_mem G S y).2 ⟨hyn, x, hx, hxy⟩)
      exact hdU (e ▸ hyu)
  have h₁ := hk.2 S {d} hS (by simp) hsep
  have h₂ := Finset.card_le_card hbd
  have h₃ := Finset.card_lt_card hUT
  omega

private theorem short_insert_connected (G : Graph) (A : Finset (Fin G.n))
    (t : Fin G.n)
    (hA : ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y)
    (ht : ∃ x ∈ A, G.graph.Adj x t) :
    ∀ x ∈ insert t A, ∀ y ∈ insert t A,
      Within G.graph (fun z => z ∈ insert t A) x y := by
  obtain ⟨d, hd, hdt⟩ := ht
  have p : ∀ x ∈ insert t A, Within G.graph (fun z => z ∈ insert t A) t x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with e | hxA
    · rw [e]
      exact .refl (by simp)
    · have q : Within G.graph (fun z => z ∈ insert t A) t d :=
        .step (.refl (by simp)) hdt.symm (Finset.mem_insert.mpr (Or.inr hd))
      exact q.trans ((hA d hd x hxA).mono
        (fun z hz => Finset.mem_insert.mpr (Or.inr hz)))
  intro x hx y hy
  exact (p x hx).reverse.trans (p y hy)

private theorem short_within_to_model {V : Type} {G : SimpleGraph V}
    {P : V → Prop} {x y : V} (h : Within G P x y) : C21.Within G P x y := by
  first
  | exact h
  | induction h with
    | refl hx => exact .refl hx
    | step q e hz ih => exact .step ih e hz

private theorem short_within_from_model {V : Type} {G : SimpleGraph V}
    {P : V → Prop} {x y : V} (h : C21.Within G P x y) : Within G P x y := by
  first
  | exact h
  | induction h with
    | refl hx => exact .refl hx
    | step q e hz ih => exact .step ih e hz

private theorem short_model_data {I V : Type} {G : SimpleGraph V}
    (M : C21.Model (⊤ : SimpleGraph I) G) :
    (∀ i, ∃ x, M.bag i x) ∧
    (∀ i j x, i ≠ j → M.bag i x → M.bag j x → False) ∧
    (∀ i x y, M.bag i x → M.bag i y → Within G (M.bag i) x y) ∧
    (∀ i j, i ≠ j → ∃ x y, M.bag i x ∧ M.bag j y ∧ G.Adj x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases M
    first | solve_by_elim | exact?
  · intro i j x hij hx hy
    cases M
    try simp only [Pairwise, Function.onFun, Set.disjoint_left] at *
    first | solve_by_elim | aesop
  · intro i x y hx hy
    apply short_within_from_model
    cases M
    first | solve_by_elim | exact?
  · intro i j hij
    have he : (⊤ : SimpleGraph I).Adj i j := by simpa using hij
    let P := M.bag
    change ∃ x y, P i x ∧ P j y ∧ G.Adj x y
    cases M
    first
    | solve_by_elim
    | have h : ∃ x, P i x ∧ ∃ y, P j y ∧ G.Adj x y := by solve_by_elim
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      exact ⟨x, y, hx, hy, hxy⟩
    | have h : ∃ x y, G.Adj x y ∧ P i x ∧ P j y := by solve_by_elim
      obtain ⟨x, y, hxy, hx, hy⟩ := h
      exact ⟨x, y, hx, hy, hxy⟩
    | aesop

private theorem short_build_model {I V : Type} {G : SimpleGraph V}
    (P : I → V → Prop)
    (hn : ∀ i, ∃ x, P i x)
    (hd : ∀ i j x, i ≠ j → P i x → P j x → False)
    (hc : ∀ i x y, P i x → P i y → Within G (P i) x y)
    (he : ∀ i j, i ≠ j → ∃ x y, P i x ∧ P j y ∧ G.Adj x y) :
    C21.IsMinor (⊤ : SimpleGraph I) G := by
  classical
  have hc' : ∀ i x y, P i x → P i y → C21.Within G (P i) x y :=
    fun i x y hx hy => short_within_to_model (hc i x y hx hy)
  refine ⟨⟨P, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    first
    | exact hn
    | exact hc'
    | intro i x y hx hy
      exact hc' i x y hx hy
    | intro i j x hx hy
      by_contra hij
      exact hd i j x hij hx hy
    | intro i j hij
      have hne : i ≠ j := by simpa using hij
      obtain ⟨x, y, hx, hy, hxy⟩ := he i j hne
      first
      | exact ⟨x, y, hx, hy, hxy⟩
      | exact ⟨x, hx, y, hy, hxy⟩
      | exact ⟨x, y, hxy, hx, hy⟩
theorem three_cut_short_four_minor : ∀ (G : Graph) (T R : Finset (Fin G.n)) (a b c : Fin G.n), KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → R ⊆ T → R.card ≤ 5 → (∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph, ∀ i x, M.bag i x → x ∈ R) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G T R a b c hk hT ha hb hc hab hac hbc hRT hR hM
  obtain ⟨M, hMR⟩ := hM
  obtain ⟨hMn, hMd, hMc, hMe⟩ := short_model_data M
  have hfull := short_full_components G T a b hk hT ha hb hab
  obtain ⟨A, hA, hAT⟩ := hfull a ha
  obtain ⟨B, hB, hBT⟩ := hfull b hb
  obtain ⟨C, hC, hCT⟩ := hfull c hc
  have hout {S : Finset (Fin G.n)} {d : Fin G.n}
      (hS : ∀ x, x ∈ S ↔ Within G.graph (fun z => z ∉ T) d x) :
      ∀ x ∈ S, x ∉ T := fun x hx => ((hS x).1 hx).finish
  have hdis {S U : Finset (Fin G.n)} {d e : Fin G.n}
      (hS : ∀ x, x ∈ S ↔ Within G.graph (fun z => z ∉ T) d x)
      (hU : ∀ x, x ∈ U ↔ Within G.graph (fun z => z ∉ T) e x)
      (hde : ¬ Within G.graph (fun z => z ∉ T) d e) :
      ∀ x ∈ S, x ∉ U := by
    intro x hx hy
    exact hde (((hS x).1 hx).trans ((hU x).1 hy).reverse)
  have htlink {S : Finset (Fin G.n)} (hS : G.boundary S = T) :
      ∀ t ∈ T, ∃ x ∈ S, G.graph.Adj x t := by
    intro t ht
    rw [← hS] at ht
    exact ((short_boundary_mem G S t).1 ht).2
  have hr : ∃ r ∈ T, r ∉ R := by
    by_contra hn
    have hsub : T ⊆ R := by
      intro x hx
      by_contra hxR
      exact hn ⟨x, hx, hxR⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨r, hrT, hrR⟩ := hr
  have hs : ∃ s ∈ T, s ∉ R ∧ s ≠ r := by
    by_contra hn
    have hsub : T ⊆ insert r R := by
      intro x hx
      by_cases hxR : x ∈ R
      · exact Finset.mem_insert.mpr (Or.inr hxR)
      · by_cases e : x = r
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact (hn ⟨x, hx, hxR, e⟩).elim
    have hle := Finset.card_le_card hsub
    have hcard : (insert r R).card = R.card + 1 := by
      first
      | exact Finset.card_insert_of_notMem hrR
      | exact Finset.card_insert_of_not_mem hrR
      | simp [hrR]
    omega
  obtain ⟨s, hsT, hsR, hsr⟩ := hs
  let D : Fin 3 → Finset (Fin G.n) :=
    Fin.cases (insert r A) (Fin.cases (insert s B) (fun _ => C))
  have hDn : ∀ i, ∃ x, x ∈ D i := by
    intro i
    fin_cases i
    · refine ⟨r, ?_⟩
      change r ∈ insert r A
      simp
    · refine ⟨s, ?_⟩
      change s ∈ insert s B
      simp
    · exact ⟨c, (hC c).2 (.refl hc)⟩
  have hDc : ∀ i x y, x ∈ D i → y ∈ D i →
      Within G.graph (fun z => z ∈ D i) x y := by
    intro i x y hx hy
    fin_cases i
    · exact short_insert_connected G A r (fun _ hx _ hy =>
        SideComponent.side_connected G T A a hA hx hy) (htlink hAT r hrT) x hx y hy
    · exact short_insert_connected G B s (fun _ hx _ hy =>
        SideComponent.side_connected G T B b hB hx hy) (htlink hBT s hsT) x hx y hy
    · exact SideComponent.side_connected G T C c hC hx hy
  have h01 : ∀ x ∈ insert r A, x ∉ insert s B := by
    intro x hx hy
    rcases Finset.mem_insert.mp hx with e | hxA
    · rw [e] at hy
      rcases Finset.mem_insert.mp hy with ers | hrB
      · exact hsr ers.symm
      · exact hout hB r hrB hrT
    · rcases Finset.mem_insert.mp hy with e | hxB
      · rw [e] at hxA
        exact hout hA s hxA hsT
      · exact hdis hA hB hab x hxA hxB
  have hinsertC {S : Finset (Fin G.n)} {t : Fin G.n}
      (ht : t ∈ T) (h : ∀ x ∈ S, x ∉ C) : ∀ x ∈ insert t S, x ∉ C := by
    intro x hx hy
    rcases Finset.mem_insert.mp hx with e | hxS
    · rw [e] at hy
      exact hout hC t hy ht
    · exact h x hxS hy
  have h02 := hinsertC hrT (hdis hA hC hac)
  have h12 := hinsertC hsT (hdis hB hC hbc)
  have hDd : ∀ i j x, i ≠ j → x ∈ D i → x ∈ D j → False := by
    intro i j x hij hx hy
    fin_cases i <;> fin_cases j <;>
      first
      | exact hij rfl
      | exact h01 x hx hy
      | exact h01 x hy hx
      | exact h02 x hx hy
      | exact h02 x hy hx
      | exact h12 x hx hy
      | exact h12 x hy hx
  have hinsertR {S : Finset (Fin G.n)} {t : Fin G.n}
      (ht : t ∉ R) (hS : ∀ x ∈ S, x ∉ T) : ∀ x ∈ insert t S, x ∉ R := by
    intro x hx hxR
    rcases Finset.mem_insert.mp hx with e | hxS
    · rw [e] at hxR
      exact ht hxR
    · exact hS x hxS (hRT hxR)
  have hDR : ∀ i x, x ∈ D i → x ∉ R := by
    intro i x hx
    fin_cases i
    · exact hinsertR hrR (hout hA) x hx
    · exact hinsertR hsR (hout hB) x hx
    · exact fun hxR => hout hC x hx (hRT hxR)
  let Link (S U : Finset (Fin G.n)) : Prop :=
    ∃ x y, x ∈ S ∧ y ∈ U ∧ G.graph.Adj x y
  have flipLink {S U : Finset (Fin G.n)} (h : Link S U) : Link U S := by
    obtain ⟨x, y, hx, hy, he⟩ := h
    exact ⟨y, x, hy, hx, he.symm⟩
  have l01 : Link (insert r A) (insert s B) := by
    obtain ⟨x, hx, he⟩ := htlink hBT r hrT
    exact ⟨r, x, by simp, Finset.mem_insert.mpr (Or.inr hx), he.symm⟩
  have l02 : Link (insert r A) C := by
    obtain ⟨x, hx, he⟩ := htlink hCT r hrT
    exact ⟨r, x, by simp, hx, he.symm⟩
  have l12 : Link (insert s B) C := by
    obtain ⟨x, hx, he⟩ := htlink hCT s hsT
    exact ⟨s, x, by simp, hx, he.symm⟩
  have hDe : ∀ i j, i ≠ j → Link (D i) (D j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact l01
      | exact flipLink l01
      | exact l02
      | exact flipLink l02
      | exact l12
      | exact flipLink l12
  have hcross : ∀ i j, ∃ x y, M.bag i x ∧ y ∈ D j ∧ G.graph.Adj x y := by
    intro i j
    obtain ⟨x, hx⟩ := hMn i
    have hxT := hRT (hMR i x hx)
    fin_cases j
    · obtain ⟨y, hy, he⟩ := htlink hAT x hxT
      exact ⟨x, y, hx, Finset.mem_insert.mpr (Or.inr hy), he.symm⟩
    · obtain ⟨y, hy, he⟩ := htlink hBT x hxT
      exact ⟨x, y, hx, Finset.mem_insert.mpr (Or.inr hy), he.symm⟩
    · obtain ⟨y, hy, he⟩ := htlink hCT x hxT
      exact ⟨x, y, hx, hy, he.symm⟩
  let P : Fin 4 ⊕ Fin 3 → Fin G.n → Prop
    | .inl i => M.bag i
    | .inr i => fun x => x ∈ D i
  have hm : C21.IsMinor (⊤ : SimpleGraph (Fin 4 ⊕ Fin 3)) G.graph := by
    apply short_build_model P
    · intro i
      cases i with
      | inl i => exact hMn i
      | inr i => exact hDn i
    · intro i j x hij hx hy
      cases i <;> cases j
      · exact hMd _ _ x (fun e => hij (congrArg Sum.inl e)) hx hy
      · exact hDR _ x hy (hMR _ x hx)
      · exact hDR _ x hx (hMR _ x hy)
      · exact hDd _ _ x (fun e => hij (congrArg Sum.inr e)) hx hy
    · intro i x y hx hy
      cases i with
      | inl i => exact hMc i x y hx hy
      | inr i => exact hDc i x y hx hy
    · intro i j hij
      cases i with
      | inl i =>
        cases j with
        | inl j => exact hMe i j (fun e => hij (congrArg Sum.inl e))
        | inr j => exact hcross i j
      | inr i =>
        cases j with
        | inl j =>
          obtain ⟨x, y, hx, hy, he⟩ := hcross j i
          exact ⟨y, x, hy, hx, he.symm⟩
        | inr j => exact hDe i j (fun e => hij (congrArg Sum.inr e))
  let e : (Fin 4 ⊕ Fin 3) ≃ Fin 7 := by
    first
    | exact finSumFinEquiv
    | exact Fintype.equivOfCardEq (by simp)
  exact JoinSeven.isMinor_reindex e (JoinSeven.top_equiv_adj e) hm

end PaperFour.ThreeCutShortFourMinor

#print axioms PaperFour.ThreeCutShortFourMinor.three_cut_short_four_minor
