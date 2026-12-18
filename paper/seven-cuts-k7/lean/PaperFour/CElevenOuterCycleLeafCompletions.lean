import PaperFour.CElevenReducedRequestPalette
import PaperFour.RootSupport
import PaperFour.RootSingletons
import PaperFour.ModelToRooted

namespace PaperFour.CElevenOuterCycleLeafCompletions
open C21 C21.Graph Finset
open scoped Classical
theorem celeven_outer_cycle_leaf_completions : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (q : Fin 7 × Fin 7) (g : Fin G.n → Fin 6), Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → Disjoint A T → let E : Finset (Fin 7 × Fin 7) := {(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)}; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (q = (1,3) ∨ q = (0,1)) → let proper := fun f : Fin G.n → Fin 6 => ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y; proper g → (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) = q)) → (∀ e p : Fin 7 × Fin 7, e ∈ E → p ∈ E → [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f : Fin G.n → Fin 6, proper f ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) = q ∨ (i,j) = e))) → let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}; (∀ (U : Finset (Fin G.n)) (r : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (K : SimpleGraph (Fin 5)), (∀ a b : Fin 5, K.Adj a b ↔ (a,b) ∈ F ∨ (b,a) ∈ F) → (∀ a : Fin 5, r a ∈ U ∧ c (r a) = a) → (∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → c x ≠ c y) → (∀ e ∈ F, Within G.graph (fun z => z ∈ U ∧ (c z = e.1 ∨ c z = e.2)) (r e.1) (r e.2)) → ∃ N : C21.Model K G.graph, (∀ a : Fin 5, N.bag a (r a)) ∧ (∀ (a : Fin 5) (z : Fin G.n), N.bag a z → z ∈ U)) → ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ i j : Fin 7, i < j → i ∉ ({q.1,q.2} : Finset (Fin 7)) → j ∉ ({q.1,q.2} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y) := by
  classical
  intro G A T t q g ht hT hAT E hE hq proper hg hcol hno F hKM
  have hnq : q ≠ (3,6) := by
    rcases hq with h | h <;> rw [h] <;> decide
  have hQ : q ∈ ({(1,3),(3,6),(0,1)} : Finset (Fin 7 × Fin 7)) := by
    rcases hq with h | h <;> rw [h] <;> decide
  let r : Fin 5 → Fin 7 := fun a =>
    if q = (1,3) then [2,6,4,5,0].get a else [4,5,6,2,3].get a
  let U : Finset (Fin G.n) := (A ∪ T).filter (fun z => g z ≠ g (t q.1))
  have hpal :=
    PaperFour.CElevenReducedRequestPalette.celeven_reduced_request_palette
      G A T t q g ht hT hE hQ hg hcol hno
  simp only [hnq, if_false] at hpal
  obtain ⟨hr, hcover, hrawrel, hU1, hU2, c, hcroot, hcproper, hcpaths⟩ := hpal
  change Function.Injective r at hr
  change (∀ i : Fin 7, i ∉ ({q.1,q.2} : Finset (Fin 7)) ↔ ∃ a, r a = i) at hcover
  have hrel (a b : Fin 5) : (a,b) ∈ F ∨ (b,a) ∈ F ↔
      a ≠ b ∧ ¬ G.graph.Adj (t (r a)) (t (r b)) := by
    first
    | exact hrawrel a b
    | simpa only [ne_eq, hnq, not_false_eq_true, true_or, and_true] using hrawrel a b
    | constructor
      · intro h
        obtain ⟨hab, hadj, _⟩ := (hrawrel a b).mp h
        exact ⟨hab, hadj⟩
      · intro h
        exact (hrawrel a b).mpr ⟨h.1, h.2, Or.inl hnq⟩
  change t q.1 ∉ U at hU1
  change t q.2 ∉ U at hU2
  let K : SimpleGraph (Fin 5) :=
    { Adj := fun a b => (a,b) ∈ F ∨ (b,a) ∈ F
      symm := by
        first
        | intro a b h
          exact h.elim Or.inr Or.inl
        | constructor
          intro a b h
          exact h.elim Or.inr Or.inl
      loopless := by
        first
        | intro a h
          exact ((hrel a a).mp h).1 rfl
        | constructor
          intro a h
          exact ((hrel a a).mp h).1 rfl }
  obtain ⟨N, hNroot, hNU⟩ :=
    hKM U (fun a => t (r a)) c K (fun _ _ => Iff.rfl) hcroot hcproper hcpaths
  have hNd : ∀ a b : Fin 5, a ≠ b → ∀ z, N.bag a z → N.bag b z → False := by
    intro a b hab z ha hb
    cases N
    first
    | solve_by_elim
    | apply hab
      solve_by_elim
    | simp only [Pairwise, Function.onFun, Set.disjoint_left, Set.mem_setOf_eq] at *
      solve_by_elim
    | simp only [Pairwise, Function.onFun, Set.disjoint_left, Set.mem_setOf_eq] at *
      apply hab
      solve_by_elim
  have hNc : ∀ (a : Fin 5) (x y : Fin G.n), N.bag a x → N.bag a y →
      Within G.graph (N.bag a) x y := by
    intro a x y hx hy
    first
    | cases N
      solve_by_elim
    | have hpre : (G.graph.induce {z | N.bag a z}).Preconnected := by
        first
        | cases N
          solve_by_elim
        | have hconn : (G.graph.induce {z | N.bag a z}).Connected := by
            cases N
            solve_by_elim
          exact hconn.preconnected
      have hw : ∀ (u v : {z // N.bag a z}),
          (G.graph.induce {z | N.bag a z}).Walk u v →
          Within G.graph (N.bag a) u.val v.val := by
        intro u v p
        induction p with
        | nil => exact Within.refl (Subtype.property _)
        | @cons u v w huv p ih =>
            have hstep : Within G.graph (N.bag a) u.val v.val :=
              .step (.refl u.property) huv v.property
            exact hstep.trans ih
      obtain ⟨p⟩ := hpre ⟨x, hx⟩ ⟨y, hy⟩
      exact hw ⟨x, hx⟩ ⟨y, hy⟩ p
  have hNe : ∀ a b : Fin 5, K.Adj a b →
      ∃ x y, N.bag a x ∧ N.bag b y ∧ G.graph.Adj x y := by
    intro a b hab
    first
    | cases N
      solve_by_elim
    | obtain ⟨x, hx, y, hy, hxy⟩ :
          ∃ x, N.bag a x ∧ ∃ y, N.bag b y ∧ G.graph.Adj x y := by
        cases N
        solve_by_elim
      exact ⟨x, y, hx, hy, hxy⟩
    | obtain ⟨x, y, hxy, hx, hy⟩ :
          ∃ x y, G.graph.Adj x y ∧ N.bag a x ∧ N.bag b y := by
        cases N
        solve_by_elim
      exact ⟨x, y, hx, hy, hxy⟩
    | cases N
      simp only [and_assoc] at *
      solve_by_elim
  let R : Finset (Fin 7) := univ.filter (fun i => i ∉ ({q.1,q.2} : Finset (Fin 7)))
  let W : Fin 7 → Finset (Fin G.n) := fun i =>
    univ.filter (fun z => ∃ a : Fin 5, r a = i ∧ N.bag a z)
  have hR (i : Fin 7) : i ∈ R ↔ ∃ a, r a = i := by
    simpa only [R, Finset.mem_filter, Finset.mem_univ, true_and] using hcover i
  have hW (i : Fin 7) (z : Fin G.n) : z ∈ W i ↔ ∃ a, r a = i ∧ N.bag a z := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
  have hUs : U ⊆ A ∪ image t R := by
    intro z hz
    have hAzT : z ∈ A ∪ T := (Finset.mem_filter.mp hz).1
    rcases Finset.mem_union.mp hAzT with hzA | hzT
    · exact Finset.mem_union.mpr (Or.inl hzA)
    · obtain ⟨i, hi⟩ := (hT z).mp hzT
      have hiz : t i ∈ U := by rw [hi]; exact hz
      have hioff : i ∉ ({q.1,q.2} : Finset (Fin 7)) := by
        intro hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm
        · exact hU1 (by simpa only [hm] using hiz)
        · exact hU2 (by simpa only [hm] using hiz)
      have hiR := (hR i).mpr ((hcover i).mp hioff)
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hiR, hi⟩))
  have hAway : ∀ i : Fin 7, t i ∉ A := by
    intro i hi
    exact Finset.disjoint_left.mp hAT hi ((hT (t i)).mpr ⟨i, rfl⟩)
  have hWs : ∀ i ∈ R, t i ∈ W i ∧ W i ⊆ A ∪ image t R := by
    intro i hi
    obtain ⟨a, ha⟩ := (hR i).mp hi
    refine ⟨(hW i (t i)).mpr ⟨a, ha, ?_⟩, ?_⟩
    · simpa only [ha] using hNroot a
    · intro z hz
      obtain ⟨b, _, hzb⟩ := (hW i z).mp hz
      exact hUs (hNU b z hzb)
  have hWd : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (W i) (W j) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨a, ha, hza⟩ := (hW i z).mp hzi
    obtain ⟨b, hb, hzb⟩ := (hW j z).mp hzj
    have hab : a ≠ b := fun h => hij (ha.symm.trans ((congrArg r h).trans hb))
    exact hNd a b hab z hza hzb
  let X : Fin 7 → Finset (Fin G.n) := fun i => if i ∈ R then W i else {t i}
  obtain ⟨hXs, hXd⟩ :=
    PaperFour.RootSingletons.root_singletons G t A R W ht hAway hWs hWd
  refine ⟨X, hXs, hXd, ?_, ?_⟩
  · intro i x hx y hy
    by_cases hi : i ∈ R
    · have hXi : X i = W i := if_pos hi
      rw [hXi] at hx hy ⊢
      obtain ⟨a, ha, hxa⟩ := (hW i x).mp hx
      obtain ⟨b, hb, hyb⟩ := (hW i y).mp hy
      have hab : a = b := hr (ha.trans hb.symm)
      have hya : N.bag a y := by rw [hab]; exact hyb
      exact (hNc a x y hxa hya).mono (fun z hz => (hW i z).mpr ⟨a, ha, hz⟩)
    · have hXi : X i = {t i} := if_neg hi
      rw [hXi] at hx hy ⊢
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact Within.refl (Finset.mem_singleton.mpr rfl)
  · intro i j hij hi hj hn
    obtain ⟨a, ha⟩ := (hcover i).mp hi
    obtain ⟨b, hb⟩ := (hcover j).mp hj
    have haR := (hR i).mpr ⟨a, ha⟩
    have hbR := (hR j).mpr ⟨b, hb⟩
    have hab : a ≠ b := fun h =>
      (ne_of_lt hij) (ha.symm.trans ((congrArg r h).trans hb))
    have hKab : K.Adj a b :=
      (hrel a b).mpr ⟨hab, by simpa only [ha, hb] using hn⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := hNe a b hKab
    have hXi : X i = W i := if_pos haR
    have hXj : X j = W j := if_pos hbR
    rw [hXi, hXj]
    exact ⟨x, (hW i x).mpr ⟨a, ha, hx⟩, y, (hW j y).mpr ⟨b, hb, hy⟩, hxy⟩

end PaperFour.CElevenOuterCycleLeafCompletions

#print axioms PaperFour.CElevenOuterCycleLeafCompletions.celeven_outer_cycle_leaf_completions
