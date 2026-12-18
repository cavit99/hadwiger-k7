import PaperFour.CliqueDiskGenuineTriangleComplementInCone
import PaperFour.CriticalSixNeighbourhoodStableBudget
import PaperFour.SideDegrees

namespace PaperFour.CliqueDiskFiveRotationFromNonseparatingTriangles
open C21 C21.Graph Finset
open scoped Classical
private theorem fiveRotation_fromRel {X : Type*} {R : X → X → Prop} {x y : X} :
    (SimpleGraph.fromRel R).Adj x y ↔ x ≠ y ∧ (R x y ∨ R y x) := by
  first
  | rfl
  | simp only [SimpleGraph.fromRel] <;> tauto

theorem clique_disk_five_rotation_from_nonseparating_triangles : ∀ (G : Graph) (E B W F L : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated E B → B.Nonempty → [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; let U := E ∪ C; Disjoint E C → Disjoint W C → G.boundary E = W ∪ C → W.card = 4 → F ⊆ W → F.card = 2 → L ⊆ E → ¬ G.graph.Adj a b → (∀ x ∈ E, ∀ y ∈ F, G.graph.Adj x y → x ∈ L) → let J : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v => u ∈ U ∧ v ∈ U ∧ (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))); let V := insert none (U.image some); let H : SimpleGraph (Option (Fin G.n)) := SimpleGraph.fromRel (fun u v => (∃ x y, u = some x ∧ v = some y ∧ J.Adj x y) ∨ (u = none ∧ ∃ x ∈ insert a (insert b L), v = some x)); let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (X : Type) (K : SimpleGraph X) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) K ∧ ¬ C21.IsMinor K33 K; planar (Option (Fin G.n)) H → (∀ (X : Type) [Fintype X] (K : SimpleGraph X) (S N : Finset X) (v : X), planar X K → (∀ x y, K.Adj x y → x ∈ S ∧ y ∈ S) → v ∈ S → N.card = 5 → (∀ x, x ∈ N ↔ K.Adj v x) → ∃ q : Fin 5 → X, Function.Injective q ∧ (∀ x, x ∈ N ↔ ∃ i, q i = x) ∧ (∀ i j, K.Adj (q i) (q j) → (let D : Finset X := {v,q i,q j}; ∀ x ∈ S \ D, ∀ y ∈ S \ D, Within K (fun w => w ∈ S \ D) x y) → i + 1 = j ∨ j + 1 = i)) → ∀ z ∈ E \ L, (U ∩ G.neighbours z).card = 5 → ∃ q : Fin 5 → Fin G.n, Function.Injective q ∧ (∀ i, q i ∈ U ∩ G.neighbours z) ∧ (∀ i j, G.graph.Adj (q i) (q j) ↔ i + 1 = j ∨ j + 1 = i) := by
  have hthird : ∀ i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      i ≠ j ∧ ∃ k : Fin 5, i ≠ k ∧ j ≠ k ∧
        ¬ (i + 1 = k ∨ k + 1 = i) ∧ ¬ (j + 1 = k ∨ k + 1 = j) := by
    decide
  classical
  have neigh (G : Graph) (x y : Fin G.n) : y ∈ G.neighbours x ↔ G.graph.Adj x y := by
    exact C21.Graph.mem_neighbours G x y
  have boundary_of_adj (G : Graph) (A : Finset (Fin G.n)) (s x : Fin G.n)
      (hs : s ∈ A) (hx : x ∉ A) (h : G.graph.Adj s x) : x ∈ G.boundary A := by
    have h₁ : ∃ y ∈ A, G.graph.Adj y x := ⟨s, hs, h⟩
    have h₂ : ∃ y ∈ A, G.graph.Adj x y := ⟨s, hs, h.symm⟩
    have hsn : s ∈ G.neighbours x := (neigh G x s).mpr h.symm
    have hxn : x ∈ G.neighbours s := (neigh G s x).mpr h
    have h₃ : ∃ y ∈ A, x ∈ G.neighbours y := ⟨s, hs, hxn⟩
    have h₄ : ∃ y ∈ A, y ∈ G.neighbours x := ⟨s, hs, hsn⟩
    have h₅ : (A ∩ G.neighbours x).Nonempty := ⟨s, Finset.mem_inter.mpr ⟨hs, hsn⟩⟩
    have h₆ : (G.neighbours x ∩ A).Nonempty := ⟨s, Finset.mem_inter.mpr ⟨hsn, hs⟩⟩
    have hdis : ¬ Disjoint A (G.neighbours x) :=
      fun hd => Finset.disjoint_left.mp hd hs hsn
    have hdis' : ¬ Disjoint (G.neighbours x) A := fun hd => hdis hd.symm
    first
    | exact (mem_vertexBoundary G.graph A x).mpr ⟨hx, h₁⟩
    | exact (Paper2.mem_vertexBoundary G.graph A x).mpr ⟨hx, h₁⟩
    | exact (PaperFour.mem_vertexBoundary G.graph A x).mpr ⟨hx, h₁⟩
    | rw [C21.Graph.mem_boundary] <;> solve_by_elim [And.intro]
    | rw [C21.Graph.mem_boundary_iff] <;> solve_by_elim [And.intro]
    | simpa only [C21.Graph.boundary, mem_vertexBoundary] using And.intro hx h₁
    | simpa only [C21.Graph.boundary, Paper2.mem_vertexBoundary] using And.intro hx h₁
    | simpa [C21.Graph.boundary, neigh, hx, h₁, h₂, h₅, h₆, hdis, hdis']
    | simp [C21.Graph.boundary, neigh, hx, h₁, h₂, h₅, h₆, hdis, hdis'] <;>
        solve_by_elim [And.intro, Exists.intro]
    | have hb : x ∈ G.boundary A ↔ x ∉ A ∧ ∃ y ∈ A, G.graph.Adj y x := by exact?
      exact hb.mpr ⟨hx, h₁⟩
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
        SimpleGraph.fromRel, hx] at h₁ h₂ h₃ h₄ h₅ h₆ hdis hdis' ⊢
      solve_by_elim [And.intro, Exists.intro]
  intro G E B W F L a b c hcrit hK hsep hB hnodup C U hdE hdW hboundary
    hW hFW hF hL hab hFadj J V H K33 planar hplan hrotation z hz hfive
  have hzE : z ∈ E := (Finset.mem_sdiff.mp hz).1
  have hzL : z ∉ L := (Finset.mem_sdiff.mp hz).2
  have hzU : z ∈ U := Finset.mem_union.mpr (Or.inl hzE)
  have hzC : z ∉ C := fun h => Finset.disjoint_left.mp hdE hzE h
  have hzA : z ∉ insert a (insert b L) := by
    intro h
    simp only [Finset.mem_insert] at h
    rcases h with h | h | h
    · exact hzC (by simp [C, h])
    · exact hzC (by simp [C, h])
    · exact hzL h
  let S := U ∩ G.neighbours z
  have hcover : G.neighbours z ⊆ S ∪ (W \ F) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxU, hx⟩))
    have hxE : x ∉ E := fun h => hxU (Finset.mem_union.mpr (Or.inl h))
    have hxC : x ∉ C := fun h => hxU (Finset.mem_union.mpr (Or.inr h))
    have hzx := (neigh G z x).mp hx
    have hxb := boundary_of_adj G E z x hzE hxE hzx
    rw [hboundary] at hxb
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
      ⟨(Finset.mem_union.mp hxb).resolve_right hxC,
        fun hxF => hzL (hFadj z hzE x hxF hzx)⟩))
  have hrest : (W \ F).card = 2 := by
    rw [Finset.card_sdiff_of_subset hFW, hW, hF]
  have hdegEq : G.deg z = (G.neighbours z).card := by
    first
    | rfl
    | exact?
  have hdeg : G.deg z ≤ 7 := by
    rw [hdegEq]
    calc
      (G.neighbours z).card ≤ (S ∪ (W \ F)).card := Finset.card_le_card hcover
      _ ≤ S.card + (W \ F).card := Finset.card_union_le _ _
      _ = 7 := by rw [show S.card = 5 from hfive, hrest]
  let RJ := fun x y : Fin G.n =>
    x ∈ U ∧ y ∈ U ∧ (((x ∈ E ∨ y ∈ E) ∧ G.graph.Adj x y) ∨
      (x ∈ C ∧ y ∈ C ∧ x ≠ y))
  let RH := fun x y : Option (Fin G.n) =>
    (∃ s t, x = some s ∧ y = some t ∧ J.Adj s t) ∨
      (x = none ∧ ∃ s ∈ insert a (insert b L), y = some s)
  have hJ {x y : Fin G.n} : J.Adj x y ↔ x ≠ y ∧ (RJ x y ∨ RJ y x) :=
    fiveRotation_fromRel
  have hH {x y : Option (Fin G.n)} : H.Adj x y ↔ x ≠ y ∧ (RH x y ∨ RH y x) :=
    fiveRotation_fromRel
  have jData {x y : Fin G.n} (h : J.Adj x y) : RJ x y := by
    rcases (hJ.mp h).2 with hxy | ⟨hy, hx, hrev⟩
    · exact hxy
    · refine ⟨hx, hy, ?_⟩
      rcases hrev with ⟨he, hadj⟩ | ⟨hyC, hxC, hne⟩
      · exact Or.inl ⟨he.symm, hadj.symm⟩
      · exact Or.inr ⟨hxC, hyC, hne.symm⟩
  have jLift {x y : Fin G.n} (hx : x ∈ U) (hy : y ∈ U)
      (h : G.graph.Adj x y) : J.Adj x y := by
    refine hJ.mpr ⟨h.ne, Or.inl ⟨hx, hy, ?_⟩⟩
    rcases Finset.mem_union.mp hx with hxE | hxC
    · exact Or.inl ⟨Or.inl hxE, h⟩
    · rcases Finset.mem_union.mp hy with hyE | hyC
      · exact Or.inl ⟨Or.inr hyE, h⟩
      · exact Or.inr ⟨hxC, hyC, h.ne⟩
  have hVsome {x : Fin G.n} (hx : x ∈ U) : some x ∈ V :=
    Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
  have coneEnds {x y : Option (Fin G.n)} (h : RH x y) : x ∈ V ∧ y ∈ V := by
    rcases h with ⟨s, t, hs, ht, hst⟩ | ⟨hs, t, ht, he⟩
    · rw [hs, ht]
      exact ⟨hVsome (jData hst).1, hVsome (jData hst).2.1⟩
    · rw [hs, he]
      refine ⟨Finset.mem_insert_self _ _, hVsome ?_⟩
      simp only [Finset.mem_insert] at ht
      rcases ht with ht | ht | ht
      · exact Finset.mem_union.mpr (Or.inr (by simp [C, ht]))
      · exact Finset.mem_union.mpr (Or.inr (by simp [C, ht]))
      · exact Finset.mem_union.mpr (Or.inl (hL ht))
  have coneSupport (x y : Option (Fin G.n)) (h : H.Adj x y) : x ∈ V ∧ y ∈ V := by
    rcases (hH.mp h).2 with hxy | hyx
    · exact coneEnds hxy
    · exact (coneEnds hyx).symm
  let N := S.image some
  have hNcard : N.card = 5 := by
    change (S.image some).card = 5
    rw [Finset.card_image_of_injective S (by
      intro x y h
      exact Option.some.inj h)]
    exact hfive
  have memN_of_jAdj {y : Fin G.n} (h : J.Adj z y) : some y ∈ N := by
    rcases jData h with ⟨_, hy, hzy | hzCy⟩
    · exact Finset.mem_image.mpr
        ⟨y, Finset.mem_inter.mpr ⟨hy, (neigh G z y).mpr hzy.2⟩, rfl⟩
    · exact (hzC hzCy.1).elim
  have hN (x : Option (Fin G.n)) : x ∈ N ↔ H.Adj (some z) x := by
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      obtain ⟨hyU, hyN⟩ := Finset.mem_inter.mp hy
      have hzy := (neigh G z y).mp hyN
      rw [← hyx]
      exact hH.mpr ⟨fun h => hzy.ne (Option.some.inj h),
        Or.inl (Or.inl ⟨z, y, rfl, rfl, jLift hzU hyU hzy⟩)⟩
    · intro hx
      rcases (hH.mp hx).2 with h | h
      · rcases h with ⟨s, t, hs, ht, hst⟩ | ⟨he, _⟩
        · rw [← Option.some.inj hs] at hst
          rw [ht]
          exact memN_of_jAdj hst
        · cases he
      · rcases h with ⟨s, t, hs, ht, hst⟩ | ⟨_, t, ht, he⟩
        · rw [← Option.some.inj ht] at hst
          rw [hs]
          exact memN_of_jAdj hst.symm
        · rw [← Option.some.inj he] at ht
          exact (hzA ht).elim
  obtain ⟨p, hpInj, hpEnum, hpOrder⟩ :=
    hrotation _ H V N (some z) hplan coneSupport (hVsome hzU) hNcard hN
  have hpLift (i : Fin 5) : ∃ x ∈ S, some x = p i :=
    Finset.mem_image.mp ((hpEnum (p i)).mpr ⟨i, rfl⟩)
  choose q hq hqp using hpLift
  have hqInj : Function.Injective q := by
    intro i j hij
    apply hpInj
    rw [← hqp i, ← hqp j, hij]
  have hqU (i : Fin 5) : q i ∈ U := (Finset.mem_inter.mp (hq i)).1
  have hqN (i : Fin 5) : q i ∈ G.neighbours z := (Finset.mem_inter.mp (hq i)).2
  have htriangle :=
    (CliqueDiskGenuineTriangleComplementInCone.clique_disk_genuine_triangle_complement_in_cone
      G E B W F L a b c hK hsep hB hnodup hdE hdW hboundary
      hW hFW hF hL hab hFadj).2
  have hconsecutive (i j : Fin 5) (hij : G.graph.Adj (q i) (q j)) :
      i + 1 = j ∨ j + 1 = i := by
    have hpAdj : H.Adj (p i) (p j) := by
      rw [← hqp i, ← hqp j]
      exact hH.mpr ⟨fun h => hij.ne (Option.some.inj h),
        Or.inl (Or.inl ⟨q i, q j, rfl, rfl, jLift (hqU i) (hqU j) hij⟩)⟩
    apply hpOrder i j hpAdj
    dsimp only
    rw [← hqp i, ← hqp j]
    have ht := htriangle z hz (q i) (hqU i) (q j) (hqU j)
      ((neigh G z (q i)).mp (hqN i)) ((neigh G z (q j)).mp (hqN j)) hij
    simpa only [H, J, V, U, C, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image,
      Finset.mem_singleton, Finset.mem_union, fiveRotation_fromRel] using ht
  refine ⟨q, hqInj, hq, fun i j => ⟨hconsecutive i j, ?_⟩⟩
  intro hcyc
  by_contra hij
  obtain ⟨hijNe, k, hikNe, hjkNe, hikCyc, hjkCyc⟩ := hthird i j hcyc
  have hik : ¬ G.graph.Adj (q i) (q k) := fun h => hikCyc (hconsecutive i k h)
  have hjk : ¬ G.graph.Adj (q j) (q k) := fun h => hjkCyc (hconsecutive j k h)
  let T : Finset (Fin G.n) := {q i, q j, q k}
  have hTcard : T.card = 3 := by
    have h₁ : q i ≠ q j := fun h => hijNe (hqInj h)
    have h₂ : q i ≠ q k := fun h => hikNe (hqInj h)
    have h₃ : q j ≠ q k := fun h => hjkNe (hqInj h)
    have hi : q i ∉ ({q j, q k} : Finset (Fin G.n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, h₁, h₂, or_false, not_false_eq_true]
    have hj : q j ∉ ({q k} : Finset (Fin G.n)) := by
      simpa only [Finset.mem_singleton] using h₃
    change (insert (q i) (insert (q j) {q k}) : Finset (Fin G.n)).card = 3
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
      Finset.card_singleton]
  have hTsub : T ⊆ G.neighbours z := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hqN i
    · exact hqN j
    · exact hqN k
  have hTindep : G.graph.IsIndepSet ↑T := by
    intro x hx y hy hne hadj
    change x ∈ T at hx
    change y ∈ T at hy
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first
      | exact hne rfl
      | exact hij hadj
      | exact hij hadj.symm
      | exact hik hadj
      | exact hik hadj.symm
      | exact hjk hadj
      | exact hjk hadj.symm
  have hbudget :=
    CriticalSixNeighbourhoodStableBudget.critical_six_neighbourhood_stable_budget
      G z T hcrit hTsub hTindep
  rw [hTcard] at hbudget
  exact (by decide : ¬ (8 ≤ (7 : ℕ))) (hbudget.trans hdeg)

end PaperFour.CliqueDiskFiveRotationFromNonseparatingTriangles

#print axioms PaperFour.CliqueDiskFiveRotationFromNonseparatingTriangles.clique_disk_five_rotation_from_nonseparating_triangles
