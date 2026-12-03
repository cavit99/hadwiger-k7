module

public import Paper2.ExtKNTW18.Configurations
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

/-- Three vertex-disjoint crosses whose feet occur in three consecutive
blocks. Each of the six paths meets the boundary only in its feet. -/
def HasThreeConsecutiveCrosses {V E : Type} (S : Society V E) : Prop :=
  ExtLinkages.CleanPathSystem S (n := 12) ![0, 1, 4, 5, 8, 9] ![2, 3, 6, 7, 10, 11]

/-- The first cross gives the legs. Each other cross supplies one neck
path and a body path whose far end is on its corresponding side. -/
theorem hasTurtle_of_threeConsecutiveCrosses {V E : Type} {S : Society V E}
    (h : HasThreeConsecutiveCrosses S) : HasTurtle S := by
  classical
  obtain ⟨t, P, hcw, hP, hdis⟩ := h
  have ht := List.nodup_ofFn.mp hcw.1
  have hne {i j : Fin 12} (hij : i ≠ j) : t i ≠ t j := ht.ne hij
  have gap {i j k : Fin 12} (hij : i < j) (hjk : j < k) :
      t j ∈ S.Ω.interval (t i) (t k) := by
    have hk : k.val < (List.ofFn t).length := by simpa only [List.length_ofFn] using k.isLt
    simpa only [List.getElem_ofFn] using S.Ω.mem_interval_of_lt hcw hij hjk hk
  have outside {a b c : V} (h : b ∈ S.Ω.interval c a) :
      b ∉ closedSocietyInterval S.Ω a c := by
    rintro (hb | hb)
    · exact h.1.2 (by simpa only [mem_insert_iff, mem_singleton_iff, or_comm] using hb)
    · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap c a) h hb
  let L := subgraphUnion S.G (P 3) (P 4)
  let Z := closedSocietyInterval S.Ω (t 7) (t 8)
  have hP3 : ExtLinkages.IsCleanBoundaryPath S (P 3) (t 5) (t 7) := hP 3
  have hP4 : ExtLinkages.IsCleanBoundaryPath S (P 4) (t 8) (t 10) := hP 4
  have hP2 : ExtLinkages.IsCleanBoundaryPath S (P 2) (t 4) (t 6) := hP 2
  have hP5 : ExtLinkages.IsCleanBoundaryPath S (P 5) (t 9) (t 11) := hP 5
  have body {i : Fin 6} {a b : V} (hP' : ExtLinkages.IsCleanBoundaryPath S (P i) a b)
      (h0 : i ≠ 0) (h1 : i ≠ 1) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      Disjoint (V(P i) \ {a, b}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar) := by
    rw [Set.disjoint_left]
    rintro v hv (hv' | hv')
    · rcases hv' with (hv' | hv') | (hv' | hv')
      · exact Set.disjoint_left.mp (hdis h0) hv.1 hv'
      · exact Set.disjoint_left.mp (hdis h1) hv.1 hv'
      · exact Set.disjoint_left.mp (hdis h3) hv.1 hv'
      · exact Set.disjoint_left.mp (hdis h4) hv.1 hv'
    · exact hv.2 (hP'.2 ▸ ⟨hv.1, hv'⟩)
  refine ⟨![t 0, t 1, t 5], ![t 2, t 3, t 10], ![P 0, P 1], L, Z,
    ![t 6, t 9], ![t 4, t 11], ![P 2, P 5], ?_, ⟨(hP 0).1, (hP 0).2.subset⟩,
    ⟨(hP 1).1, (hP 1).2.subset⟩, ?_, hdis (by decide), ?_, ?_, hne (by decide), ?_, ?_, ?_, ?_⟩
  · apply hcw.sublist
    simp only [List.ofFn_succ, List.ofFn_zero]
    change [t 0, t 1, t 2, t 3, t 5, t 10].Sublist
      [t 0, t 1, t 2, t 3, t 4, t 5, t 6, t 7, t 8, t 9, t 10, t 11]
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · right
    refine ⟨t 7, t 8, P 3, P 4, Or.inr (gap (by decide) (by decide)),
      Or.inr (gap (by decide) (by decide)), ⟨hP3.1, hP3.2.subset⟩,
      ⟨Society.IsOmegaPathWithEnds.symm S hP4.1, hP4.2.subset.trans (pair_comm _ _).subset⟩,
      (hdis (by decide : (3 : Fin 6) ≠ 4)).inter_eq.subset.trans (empty_subset _), rfl, ?_⟩
    change Z = (if t 7 = t 8 then {t 7}
      else if S.Ω.IsClockwise3 (t 5) (t 7) (t 8) ∨ t 7 = t 5 ∨ t 8 = t 10
      then closedSocietyInterval S.Ω (t 7) (t 8) else closedSocietyInterval S.Ω (t 8) (t 7))
    rw [ite_eq_right (hne (by decide)), ite_eq_left (Or.inl (gap (by decide) (by decide)).2)]
  · exact disjoint_union_right.mpr ⟨hdis (by decide), hdis (by decide)⟩
  · exact disjoint_union_right.mpr ⟨hdis (by decide), hdis (by decide)⟩
  · have h4 : t 4 ∈ S.Ω.interval (t 10) (t 5) :=
      S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_rotate_left (gap (by decide) (by decide)))
    have h11 : t 11 ∈ S.Ω.interval (t 10) (t 5) :=
      S.Ω.mem_interval_rotate_left (gap (by decide) (by decide))
    intro j
    fin_cases j
    · refine ⟨Or.inr (Or.inr h4), ?_⟩
      change t 4 ∉ ({t 5, t 10} : Set V)
      simpa only [mem_insert_iff, mem_singleton_iff, not_or] using
          And.intro (hne (by decide : (4 : Fin 12) ≠ 5)) (hne (by decide : (4 : Fin 12) ≠ 10))
    · refine ⟨Or.inr (Or.inr h11), ?_⟩
      change t 11 ∉ ({t 5, t 10} : Set V)
      simpa only [mem_insert_iff, mem_singleton_iff, not_or] using
          And.intro (hne (by decide : (11 : Fin 12) ≠ 5)) (hne (by decide : (11 : Fin 12) ≠ 10))
  · intro hpair
    have ha := hpair (show t 4 ∈ ({t 4, t 11} : Set V) by simp)
    rcases ha with ha | ha
    · exact Set.disjoint_left.mp (hdis (by decide : (2 : Fin 6) ≠ 0)) hP2.1.1.left_mem ha
    · exact outside (gap (by decide) (by decide)) ha
  · intro hpair
    have hb := hpair (show t 11 ∈ ({t 4, t 11} : Set V) by simp)
    rcases hb with hb | hb
    · exact Set.disjoint_left.mp (hdis (by decide : (5 : Fin 6) ≠ 1)) hP5.1.1.right_mem hb
    · exact outside (S.Ω.mem_interval_rotate_left (gap (by decide) (by decide))) hb
  · intro i
    fin_cases i
    · have hq : ExtLinkages.IsCleanBoundaryPath S (P 2) (t 6) (t 4) :=
        ⟨Society.IsOmegaPathWithEnds.symm S hP2.1, hP2.2.trans (pair_comm _ _)⟩
      exact ⟨⟨gap (by decide) (by decide), outside
        (S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_rotate_left (gap (by decide) (by decide))))⟩,
        hq.1.1, body hq (by decide) (by decide) (by decide) (by decide)⟩
    · exact ⟨⟨gap (by decide) (by decide),
        outside (S.Ω.mem_interval_rotate_left (gap (by decide) (by decide)))⟩,
        hP5.1.1, body hP5 (by decide) (by decide) (by decide) (by decide)⟩

end Paper2.ExtKNTW18
