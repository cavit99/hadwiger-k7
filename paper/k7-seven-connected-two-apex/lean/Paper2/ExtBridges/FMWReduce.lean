module

public import Paper2.ExtBridges.FMWCycle
import Paper2.ExtBridges.FMWContraction
import Paper2.ExtBridges.FMWAlternating

public section

namespace Paper2.ExtBridges

open Set SimpleGraph GraphMinor.Crossing

variable {V : Type} {G : SimpleGraph V} {x : Fin 4 ↪ V}

private theorem walk_length_pos {a b : V} (p : G.Walk a b) (hab : a ≠ b) :
    0 < p.length := by
  by_contra! h
  exact hab ((p.getVert_zero).symm.trans (p.getVert_of_length_le h))

private theorem walk_neighbor_in_support {a b z : V} (p : G.Walk a b) (h : 0 < p.length)
    (hz : z ∈ p.support) : ∃ v ∈ p.support, G.Adj z v := by
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hlt : k < p.length
  · exact ⟨p.getVert (k + 1), p.getVert_mem_support _, p.adj_getVert_succ hlt⟩
  · have he : k - 1 + 1 = k := by omega
    have hadj := p.adj_getVert_succ (show k - 1 < p.length by omega)
    rw [he] at hadj
    exact ⟨p.getVert (k - 1), p.getVert_mem_support _, hadj.symm⟩

private theorem transfer_on_arcs (R : FourRootRim G x) {i : Fin 4} {u v : V}
    (hu : u ∉ range x) (hui : u ∈ (R.arc i).support) (hvi : v ∈ (R.arc i).support) :
    ∀ j, u ∈ (R.arc j).support → v ∈ (R.arc j).support := by
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ hvi
  · exact (hu (R.intersect h hj hui)).elim

private theorem interior_link_not_root {a b : Fin 4}
    {p : G.Walk (x a) (x b)} (hp : p.IsPath) {k : ℕ} (hk : 0 < k) (hlt : k < p.length)
    (other : ∀ i, i ≠ a → i ≠ b → x i ∉ p.support) : p.getVert k ∉ range x := by
  rintro ⟨i, hi⟩
  by_cases ha : i = a
  · subst i
    exact (Nat.ne_of_gt hk) ((hp.getVert_eq_start_iff hlt.le).mp hi.symm)
  by_cases hb : i = b
  · subst i
    exact (Nat.ne_of_lt hlt) ((hp.getVert_eq_end_iff hlt.le).mp hi.symm)
  exact other i ha hb (by rw [hi]; exact p.getVert_mem_support k)

variable (R : FourRootRim G x) (p : G.Walk (x 0) (x 2)) (q : G.Walk (x 1) (x 3))

/-- Each witness path containing the removed vertex also contains its image.
Hence projection creates no intersections between the witness paths. -/
private def RimContraction (u v : V) : Prop :=
  G.Adj u v ∧ u ∉ range x ∧
  (u ∈ p.support → v ∈ p.support) ∧ (u ∈ q.support → v ∈ q.support) ∧
  (∀ i, u ∈ (R.arc i).support → v ∈ (R.arc i).support)

/-- The conditions in the reduced alternating case of Fabila-Monroy and
Wood's Lemma 7. The two link paths cover the rim and have no off-rim vertices. -/
private structure AlternatingRootRim : Prop where
  coverRim : ∀ i z, z ∈ (R.arc i).support → z ∈ p.support ∨ z ∈ q.support
  coverLinks : ∀ z, z ∈ p.support ∨ z ∈ q.support → ∃ i, z ∈ (R.arc i).support
  alternates : ∀ i k, k < (R.arc i).length →
    ((R.arc i).getVert k ∈ p.support ↔ (R.arc i).getVert (k + 1) ∉ p.support)
  farStart : 1 < p.length → ∀ i, p.getVert 1 ∈ (R.arc i).support → x 0 ∉ (R.arc i).support
  farEnd : 1 < p.length → ∀ i,
    p.reverse.getVert 1 ∈ (R.arc i).support → x 2 ∉ (R.arc i).support

private theorem alternating_of_no_rimContraction (hp : p.IsPath)
    (disj : Disjoint {z | z ∈ p.support} {z | z ∈ q.support})
    (none : ¬ ∃ u v, RimContraction R p q u v ∧
      (u ∈ p.support ∨ u ∈ q.support ∨ ∃ i, u ∈ (R.arc i).support)) :
    AlternatingRootRim R p q := by
  have no_pq {z : V} (hr : z ∈ p.support) (hb : z ∈ q.support) : False :=
    Set.disjoint_left.mp disj hr hb
  have even_roots : ∀ i : Fin 4, x i ∈ p.support ↔ i = 0 ∨ i = 2 := by
    have h1 : x 1 ∉ p.support := fun h => no_pq h q.start_mem_support
    have h3 : x 3 ∉ p.support := fun h => no_pq h q.end_mem_support
    intro i
    fin_cases i <;> simp [p.start_mem_support, p.end_mem_support, h1, h3]
  have root_covered (i : Fin 4) : x i ∈ p.support ∨ x i ∈ q.support := by
    fin_cases i
    · exact Or.inl p.start_mem_support
    · exact Or.inr q.start_mem_support
    · exact Or.inl p.end_mem_support
    · exact Or.inr q.end_mem_support
  -- A vertex used only by the rim or only by a link can be contracted along that path.
  have coverRim (i : Fin 4) (u : V) (hui : u ∈ (R.arc i).support) :
      u ∈ p.support ∨ u ∈ q.support := by
    by_contra! hu
    have huRoot : u ∉ range x := by
      rintro ⟨j, rfl⟩
      exact (root_covered j).elim hu.1 hu.2
    have hnext : i ≠ i + 1 := by fin_cases i <;> decide
    obtain ⟨v, hvi, hadj⟩ := walk_neighbor_in_support (R.arc i)
      (walk_length_pos _ (x.injective.ne hnext)) hui
    exact none ⟨u, v, ⟨hadj, huRoot, fun h => (hu.1 h).elim, fun h => (hu.2 h).elim,
      transfer_on_arcs R huRoot hui hvi⟩, Or.inr (Or.inr ⟨i, hui⟩)⟩
  have coverLinks (u : V) (hu : u ∈ p.support ∨ u ∈ q.support) :
      ∃ i, u ∈ (R.arc i).support := by
    by_contra! h
    have huRoot : u ∉ range x := by
      rintro ⟨i, rfl⟩
      exact h i (R.arc i).start_mem_support
    rcases hu with hp' | hq'
    · obtain ⟨v, hv, hadj⟩ := walk_neighbor_in_support p
        (walk_length_pos p (x.injective.ne (by decide))) hp'
      exact none ⟨u, v, ⟨hadj, huRoot, fun _ => hv, fun h => (no_pq hp' h).elim,
        fun i h' => (h i h').elim⟩, Or.inl hp'⟩
    · obtain ⟨v, hv, hadj⟩ := walk_neighbor_in_support q
        (walk_length_pos q (x.injective.ne (by decide))) hq'
      exact none ⟨u, v, ⟨hadj, huRoot, fun h => (no_pq h hq').elim, fun _ => hv,
        fun i h' => (h i h').elim⟩, Or.inr (Or.inl hq')⟩
  have opposite_roots (i : Fin 4) : x i ∈ p.support ↔ x (i + 1) ∉ p.support := by
    fin_cases i <;> simp [even_roots, Fin.reduceAdd]
  have different (i : Fin 4) {a b : V} (ha : a ∈ (R.arc i).support)
      (hb : b ∈ (R.arc i).support) (h : G.Adj a b) :
      ¬ (a ∈ p.support ↔ b ∈ p.support) := by
    intro heq
    have one_nonroot : a ∉ range x ∨ b ∉ range x := by
      by_contra! hh
      obtain ⟨j, rfl⟩ := hh.1
      obtain ⟨k, rfl⟩ := hh.2
      have hop := opposite_roots i
      rcases R.root_mem ha with rfl | rfl <;> rcases R.root_mem hb with rfl | rfl
      · exact h.ne rfl
      · tauto
      · tauto
      · exact h.ne rfl
    have impossible {u v : V} (hu : u ∈ (R.arc i).support) (hv : v ∈ (R.arc i).support)
        (hadj : G.Adj u v) (hn : u ∉ range x) (same : u ∈ p.support ↔ v ∈ p.support) :
        False := by
      have hq' (hb' : u ∈ q.support) : v ∈ q.support :=
        (coverRim i v hv).resolve_left (fun h' => no_pq (same.mpr h') hb')
      exact none ⟨u, v, ⟨hadj, hn, same.mp, hq', transfer_on_arcs R hn hu hv⟩,
        Or.inr (Or.inr ⟨i, hu⟩)⟩
    exact one_nonroot.elim (fun ha' => impossible ha hb h ha' heq)
      (fun hb' => impossible hb ha h.symm hb' heq.symm)
  have far {z t : V} (i : Fin 4) (hz : z ∈ (R.arc i).support)
      (ht : t ∈ (R.arc i).support) (hadj : G.Adj z t) (hp' : z ∈ p.support)
      (htp : t ∈ p.support) (hn : z ∉ range x) : False :=
    none ⟨z, t, ⟨hadj, hn, fun _ => htp, fun h => (no_pq hp' h).elim,
      transfer_on_arcs R hn hz ht⟩, Or.inl hp'⟩
  refine ⟨coverRim, coverLinks, ?_, ?_, ?_⟩
  · intro i k hk
    have hd := different i ((R.arc i).getVert_mem_support k)
      ((R.arc i).getVert_mem_support (k + 1)) ((R.arc i).adj_getVert_succ hk)
    tauto
  · intro hl i hz ht
    apply far i hz ht (by simpa using (p.adj_getVert_succ (show 0 < p.length by omega)).symm)
      (p.getVert_mem_support 1) p.start_mem_support
    refine interior_link_not_root hp (by decide) hl ?_
    intro j hj0 hj2
    exact fun hm => (even_roots j).mp hm |>.elim hj0 hj2
  · intro hl i hz ht
    have hl' : 1 < p.reverse.length := by simpa using hl
    have hr : p.reverse.getVert 1 ∈ p.support := by simp
    apply far i hz ht (by simpa using (p.reverse.adj_getVert_succ
      (show 0 < p.reverse.length by omega)).symm) hr p.end_mem_support
    refine interior_link_not_root hp.reverse (by decide) hl' ?_
    intro j hj2 hj0 hm
    exact ((even_roots j).mp (by simpa using hm)).elim hj0 hj2

private noncomputable def contractPath [DecidableEq V] {u v a b : V}
    (huv : u ≠ v) (ha : a ≠ u) (hb : b ≠ u) (p : G.Walk a b) :
    (contractGraph G u v).Walk a b :=
  (contractWalk huv p).bypass.copy (contractVertex_of_ne ha) (contractVertex_of_ne hb)

private theorem contractPath_support [DecidableEq V] {u v a b : V}
    (huv : u ≠ v) (ha : a ≠ u) (hb : b ≠ u) (p : G.Walk a b)
    (h : u ∈ p.support → v ∈ p.support) :
    ∀ z ∈ (contractPath huv ha hb p).support, z ≠ u ∧ z ∈ p.support := by
  intro z hz
  simp only [contractPath, Walk.support_copy] at hz
  obtain ⟨y, hy, rfl⟩ := (mem_support_contractWalk huv p z).mp
    ((contractWalk huv p).support_bypass_subset_support hz)
  refine ⟨contractVertex_ne_removed huv y, ?_⟩
  by_cases hyu : y = u
  · subst y
    simpa only [contractVertex_self] using h hy
  · simpa only [contractVertex_of_ne hyu] using hy

private theorem contractPath_isPath [DecidableEq V] {u v a b : V}
    (huv : u ≠ v) (ha : a ≠ u) (hb : b ≠ u) (p : G.Walk a b) :
    (contractPath huv ha hb p).IsPath := by
  unfold contractPath
  rw [Walk.isPath_copy]
  exact (contractWalk huv p).bypass_isPath

private def rimWitnessesOn (S : Finset V) : Prop :=
  (∀ z ∈ p.support, z ∈ S) ∧ (∀ z ∈ q.support, z ∈ S) ∧
    ∀ i z, z ∈ (R.arc i).support → z ∈ S

/-- Fabila-Monroy and Wood, Lemma 7. A cycle through the four roots together
with a linkage between its opposite roots yields a rooted clique minor. -/
theorem rootedK4_of_rim_and_linkage [Finite V]
    (R : FourRootRim G x) (p : G.Walk (x 0) (x 2)) (q : G.Walk (x 1) (x 3))
    (hp : p.IsPath) (hq : q.IsPath)
    (disj : Disjoint {z | z ∈ p.support} {z | z ∈ q.support}) :
    ∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i := by
  classical
  let := Fintype.ofFinite V
  -- The ambient vertex type stays fixed. Every contraction erases one used vertex.
  suffices main : ∀ S : Finset V, ∀ (H : SimpleGraph V) (T : FourRootRim H x)
      (P : H.Walk (x 0) (x 2)) (Q : H.Walk (x 1) (x 3)), P.IsPath → Q.IsPath →
      Disjoint {z | z ∈ P.support} {z | z ∈ Q.support} →
      rimWitnessesOn T P Q S → ∃ M : MinorModel (clique 4) H, ∀ i, x i ∈ M.bag i by
    exact main Finset.univ G R p q hp hq disj ⟨fun _ _ => Finset.mem_univ _,
      fun _ _ => Finset.mem_univ _, fun _ _ _ => Finset.mem_univ _⟩
  intro S
  induction S using Finset.eraseInduction with
  | _ S ih =>
    intro H T P Q hP hQ hd hS
    by_cases hex : ∃ u v, RimContraction T P Q u v ∧
        (u ∈ P.support ∨ u ∈ Q.support ∨ ∃ i, u ∈ (T.arc i).support)
    · obtain ⟨u, v, ⟨hadj, hroot, hkeepP, hkeepQ, hkeepArc⟩, hu⟩ := hex
      have hroot' (i : Fin 4) : x i ≠ u := fun he => hroot ⟨i, he⟩
      have huS : u ∈ S := hu.elim (hS.1 u) (fun h =>
        h.elim (hS.2.1 u) (fun ⟨i, hi⟩ => hS.2.2 i u hi))
      let project {i j : Fin 4} (W : H.Walk (x i) (x j)) :=
        contractPath hadj.ne (hroot' i) (hroot' j) W
      have hproject {i j : Fin 4} (W : H.Walk (x i) (x j))
          (hkeep : u ∈ W.support → v ∈ W.support) {z : V} (hz : z ∈ (project W).support) :
          z ≠ u ∧ z ∈ W.support := contractPath_support hadj.ne _ _ W hkeep z hz
      have hpath {i j : Fin 4} (W : H.Walk (x i) (x j)) : (project W).IsPath :=
        contractPath_isPath hadj.ne _ _ W
      let T' : FourRootRim (contractGraph H u v) x :=
        ⟨fun i => project (T.arc i), fun i => hpath (T.arc i),
          fun {i j} h => T.root_mem (i := i) (j := j) (hproject _ (hkeepArc i) h).2,
          fun {i j} hij {z} hz hz' =>
            T.intersect hij (v := z) (hproject _ (hkeepArc i) hz).2
              (hproject _ (hkeepArc j) hz').2⟩
      have hdisj : Disjoint {z | z ∈ (project P).support} {z | z ∈ (project Q).support} :=
        Set.disjoint_left.mpr (fun _ hz hz' =>
          Set.disjoint_left.mp hd (hproject _ hkeepP hz).2 (hproject _ hkeepQ hz').2)
      have htrack : rimWitnessesOn T' (project P) (project Q) (S.erase u) := by
        refine ⟨?_, ?_, ?_⟩
        · intro z hz
          obtain ⟨hne, hold⟩ := hproject _ hkeepP hz
          exact Finset.mem_erase.mpr ⟨hne, hS.1 z hold⟩
        · intro z hz
          obtain ⟨hne, hold⟩ := hproject _ hkeepQ hz
          exact Finset.mem_erase.mpr ⟨hne, hS.2.1 z hold⟩
        · intro i z hz
          obtain ⟨hne, hold⟩ := hproject _ (hkeepArc i) hz
          exact Finset.mem_erase.mpr ⟨hne, hS.2.2 i z hold⟩
      obtain ⟨M, hM⟩ := ih u huS _ T' (project P) (project Q) (hpath P) (hpath Q) hdisj htrack
      exact liftRootedContract hadj M x (fun i => by
        rw [contractVertex_of_ne (hroot' i)]
        exact hM i)
    · have h := alternating_of_no_rimContraction T P Q hP hd hex
      exact rootedK4_of_alternating_rim T P Q hP hQ hd h.coverRim h.coverLinks
        h.alternates h.farStart h.farEnd

end Paper2.ExtBridges
