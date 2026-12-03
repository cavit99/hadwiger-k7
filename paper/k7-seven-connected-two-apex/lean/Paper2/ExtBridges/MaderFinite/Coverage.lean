module

public import Paper2.ExtBridges.MaderFinite.Codes

@[expose] public section

namespace Paper2.ExtBridges.MaderFinite

open SimpleGraph Set

/-- In the same order as the admissible last rows, each entry gives a child
index and a relabelling of the extension. -/
abbrev Extensions := List (ℕ × ℕ)

abbrev ExtensionRow := ℕ × Extensions

def checkRow (n : ℕ) (next : Array ℕ) (parent : ℕ) (row : Extensions) : Bool :=
  let candidates := candidateMasks n parent
  (candidates.length == row.length) &&
    (candidates.zip row).all fun (m, j, w) =>
      match next[j]? with
      | some code => checkRelabel (n + 1) (extend n parent m) code w
      | none => false

def checkRows (n : ℕ) (next : Array ℕ) (rs : List ExtensionRow) : Bool :=
  rs.all fun (parent, row) => checkRow n next parent row

theorem checkRows_append (n : ℕ) (next : Array ℕ) (a b : List ExtensionRow) :
    checkRows n next (a ++ b) = (checkRows n next a && checkRows n next b) :=
  List.all_append

theorem child_of_checkRow {n a m : ℕ} {next : Array ℕ} {row : Extensions}
    (hr : checkRow n next a row = true) (hm : m ∈ candidateMasks n a) :
    ∃ b ∈ next.toList, Nonempty (graph (n + 1) (extend n a m) ≃g graph (n + 1) b) := by
  obtain ⟨hl, hcheck⟩ := Bool.and_eq_true_iff.mp hr
  have hl' : (candidateMasks n a).length = row.length := beq_iff_eq.mp hl
  obtain ⟨i, hi, hmi⟩ := List.mem_iff_getElem.mp hm
  have hit : i < ((candidateMasks n a).zip row).length := by
    rw [List.length_zip, ← hl', min_self]
    exact hi
  have hh := List.all_eq_true.mp hcheck _ (List.getElem_mem hit)
  simp only [List.getElem_zip, hmi] at hh
  split at hh
  · rename_i b he
    refine ⟨b, ?_, iso_of_checkRelabel hh⟩
    simpa using (Array.mem_iff_getElem?.mpr ⟨_, he⟩ : b ∈ next)
  · contradiction

/-- Coverage is checked by extending each catalogue entry by each admissible
last row. The arithmetic certificate for each extension is only a
permutation and an index, so the generator need not be trusted. -/
theorem catalogue_covers (level : ℕ → Array ℕ) (rows : ℕ → List ExtensionRow)
    (base : 0 ∈ (level 0).toList)
    (parents : ∀ n < 9, (rows n).map Prod.fst = (level n).toList)
    (verified : ∀ n < 9, checkRows n (level (n + 1)) (rows n) = true)
    {n : ℕ} (hn : n ≤ 9) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : ∀ i, Gᶜ.degree i ≤ 3) :
    ∃ a ∈ (level n).toList, Nonempty (G ≃g graph n a) := by
  classical
  induction n with
  | zero =>
    exact ⟨0, base, ⟨⟨Equiv.refl _, fun {i} => Fin.elim0 i⟩⟩⟩
  | succ n ih =>
    have hn' : n < 9 := by omega
    let J := G.comap Fin.castSucc
    have hJ (i : Fin n) : Jᶜ.degree i ≤ 3 := by
      let f (j : Jᶜ.neighborSet i) : Gᶜ.neighborSet i.castSucc := ⟨j.val.castSucc,
        fun h => j.property.1 (Fin.castSucc_injective _ h), j.property.2⟩
      have hf : Function.Injective f := fun _ _ h =>
        Subtype.ext (Fin.castSucc_injective _ (congrArg Subtype.val h))
      have hs := Nat.card_le_card_of_injective f hf
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_neighborSet, ncard_neighborSet] at hs
      exact hs.trans (hG i.castSucc)
    obtain ⟨a, ha, ⟨e⟩⟩ := ih (by omega) J hJ
    obtain ⟨m, hm, ⟨extendE⟩⟩ := extend_iso hn'.le G e
    have hComp : Gᶜ ≃g (graph (n + 1) (extend n a m))ᶜ :=
      ⟨extendE.toEquiv, fun {i j} => and_congr extendE.injective.ne_iff extendE.map_rel_iff.not⟩
    have hSparse : sparse (n + 1) (extend n a m) 3 := by
      rw [sparse_iff]
      intro j
      obtain ⟨i, rfl⟩ := hComp.surjective j
      rw [hComp.degree_eq]
      exact hG i
    have hmask : m ∈ candidateMasks n a :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hm, allowed_of_sparse_extend hn'.le hSparse⟩
    rw [← parents n hn'] at ha
    obtain ⟨⟨a', row⟩, hrow, rfl⟩ := List.mem_map.mp ha
    have hCheck := List.all_eq_true.mp (verified n hn') _ hrow
    obtain ⟨b, hb, ⟨f⟩⟩ := child_of_checkRow hCheck hmask
    exact ⟨b, hb, ⟨extendE.trans f⟩⟩

end Paper2.ExtBridges.MaderFinite
