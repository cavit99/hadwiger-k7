import C21.RootedSeparation

/-! Extend disjoint rooted fan branches in a punctured finite shore. -/

namespace C21.Graph.FanBags

variable {G : Graph} {k : ℕ} {W A : Finset (Fin G.n)} {r : Fin k ↪ Fin G.n} {v : Fin G.n}

structure Bags (G : Graph) (W : Finset (Fin G.n)) {k : ℕ} (r : Fin k ↪ Fin G.n)
    (v : Fin G.n) where
  bag : Fin k → Finset (Fin G.n)
  rooted : ∀ i, r i ∈ bag i
  support : ∀ i, bag i ⊆ W
  exclusive : ∀ {i j x}, x ∈ bag i → x ∈ bag j → i = j
  connected : ∀ {i x y}, x ∈ bag i → y ∈ bag i → Within G.graph (fun z => z ∈ bag i) x y
  touch : ∀ i, ∃ x ∈ bag i, G.graph.Adj v x

private def Bags.used (P : Bags G W r v) := Finset.univ.biUnion P.bag

private theorem mem_used (P : Bags G W r v) (x) : x ∈ P.used ↔ ∃ i, x ∈ P.bag i := by
  simp [Bags.used]

private theorem Bags.extend (P : Bags G W r v) (i : Fin k) {x y}
    (xw : x ∈ W) (fresh : x ∉ P.used) (hy : y ∈ P.bag i) (adj : G.graph.Adj x y) :
    ∃ Q : Bags G W r v, P.used ⊂ Q.used := by
  classical
  let bag (j : Fin k) := if j = i then insert x (P.bag j) else P.bag j
  have old (j) : P.bag j ⊆ bag j := by
    by_cases h : j = i <;> simp [bag,h]
  have xi : x ∈ bag i := by simp [bag]
  have mem {j z} (h : z ∈ bag j) : z ∈ P.bag j ∨ (z = x ∧ j = i) := by
    by_cases e : j = i
    · subst j; simpa [bag,or_comm] using h
    · exact Or.inl (by simpa [bag,e] using h)
  let Q : Bags G W r v :=
    { bag := bag
      rooted := fun j => old j (P.rooted j)
      support := by
        intro j z hz
        rcases mem hz with h|⟨rfl,rfl⟩
        · exact P.support _ h
        · exact xw
      exclusive := by
        intro j l z hz ht
        rcases mem hz with h|⟨rfl,rfl⟩ <;> rcases mem ht with t|⟨eq,idx⟩
        · exact P.exclusive h t
        · exact (fresh ((mem_used P _).mpr ⟨_,eq ▸ h⟩)).elim
        · exact (fresh ((mem_used P _).mpr ⟨_,t⟩)).elim
        · exact idx.symm
      connected := by
        intro j a b ha hb
        have walk (c) (hc : c ∈ bag j) : Within G.graph (fun u => u ∈ bag j) c (r j) := by
          rcases mem hc with h|⟨rfl,rfl⟩
          · exact (P.connected h (P.rooted j)).mono (fun _ h => old j h)
          · exact ((Within.refl xi).step adj (old _ hy)).trans
              ((P.connected hy (P.rooted _)).mono (fun _ h => old _ h))
        exact (walk a ha).trans (walk b hb).reverse
      touch := by
        intro j
        obtain ⟨z,hz,e⟩ := P.touch j
        exact ⟨z,old j hz,e⟩ }
  refine ⟨Q,Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨j,h⟩ := (mem_used P _).mp hz
    exact (mem_used Q _).mpr ⟨j,old j h⟩
  · intro eq
    exact fresh (eq.symm ▸ (mem_used Q _).mpr ⟨i,xi⟩)

/-- Extend the bags until no unused vertex of the host touches one. -/
theorem saturate (P : Bags G W r v) :
    ∃ Q : Bags G W r v, ∀ x ∈ W, ∀ i y, y ∈ Q.bag i → G.graph.Adj x y →
      ∃ j, x ∈ Q.bag j := by
  classical
  let possible (n : ℕ) := ∃ Q : Bags G W r v, (W \ Q.used).card = n
  have ex : ∃ n, possible n := ⟨_,P,rfl⟩
  obtain ⟨Q,size⟩ := Nat.find_spec ex
  refine ⟨Q,?_⟩
  intro x xw i y hy edge
  apply Classical.byContradiction
  intro no
  obtain ⟨R,strict⟩ := Q.extend i xw (fun t => no ((mem_used Q _).mp t)) hy edge
  have sub (B : Bags G W r v) : B.used ⊆ W := by
    intro z hz
    obtain ⟨j,h⟩ := (mem_used B _).mp hz
    exact B.support j h
  have lower := Nat.find_min' ex (show possible (W \ R.used).card from ⟨R,rfl⟩)
  have d := Finset.card_lt_card strict
  have u := Finset.card_sdiff_add_card_eq_card (sub Q)
  have w := Finset.card_sdiff_add_card_eq_card (sub R)
  omega

/-- If every nonempty interior set has at least two boundary vertices,
saturated bags cover the whole punctured shore. -/
theorem cover (P : Bags G ((A ∪ G.boundary A).erase v) r v)
    (roots : G.boundary A = Finset.univ.image r) (_hv : v ∈ A) (hk : 2 ≤ k)
    (internal : ∀ Z ⊆ A, Z.Nonempty → k ≤ (G.boundary Z).card) :
    ∃ Q : Bags G ((A ∪ G.boundary A).erase v) r v,
      ∀ x ∈ (A ∪ G.boundary A).erase v, ∃ i, x ∈ Q.bag i := by
  classical
  let W := (A ∪ G.boundary A).erase v
  obtain ⟨Q,sat⟩ := saturate P
  let U := W \ Q.used
  have sub : U ⊆ A := by
    intro x hx
    obtain ⟨xw,fresh⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_union.mp (Finset.mem_erase.mp xw).2 with h|h
    · exact h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (roots ▸ h)
      exact (fresh ((mem_used Q _).mpr ⟨i,Q.rooted i⟩)).elim
  refine ⟨Q,?_⟩
  intro x xw
  apply Classical.byContradiction
  intro no
  have bound := internal U sub ⟨x,Finset.mem_sdiff.mpr ⟨xw,fun h => no ((mem_used Q _).mp h)⟩⟩
  have little : G.boundary U ⊆ {v} := by
    intro y hy
    obtain ⟨out,a,au,e⟩ := (mem_vertexBoundary _ _ _).mp hy
    by_contra outside
    have yv : y ≠ v := fun eq => outside (Finset.mem_singleton.mpr eq)
    have yw : y ∈ W := Finset.mem_erase.mpr ⟨yv,by
      by_cases ya : y ∈ A
      · exact Finset.mem_union_left _ ya
      · exact Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨ya,a,sub au,e⟩)⟩
    have used : y ∈ Q.used := by
      by_contra fresh
      exact out (Finset.mem_sdiff.mpr ⟨yw,fresh⟩)
    obtain ⟨i,hi⟩ := (mem_used Q _).mp used
    exact (Finset.mem_sdiff.mp au).2 ((mem_used Q _).mpr (sat a (Finset.mem_sdiff.mp au).1 i y hi e))
  have count := Finset.card_le_card little
  simp only [Finset.card_singleton] at count
  omega

end C21.Graph.FanBags
