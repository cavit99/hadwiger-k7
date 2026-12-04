module

public import Paper2.HighTangle.Society
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Restriction

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09

variable {V E : Type}

/-- A split turtle neck either already has a full neck bump, consists
of two disjoint bumps, or gives a full bump by forgetting its shared
intermediate foot from the cyclic boundary. -/
theorem receiver_normalize_split_turtle_neck (S : Society V E) (u v x y : V) (P Q : Graph V E)
    (hUV : u ≠ v) (hp : IsBump S P u x) (hq : IsBump S Q v y)
    (meet : V(P) ∩ V(Q) ⊆ ({u, x} : Set V) ∩ {v, y}) :
    IsBump S P u v ∨ IsBump S Q v u ∨ Disjoint V(P) V(Q) ∨
      ∃ U : Society V E, U.G = S.G ∧ S.Ω.IsRestriction {x}ᶜ U.Ω ∧
        IsBump U (subgraphUnion S.G P Q) u v := by
  classical
  by_cases hxv : x = v
  · exact Or.inl (hxv ▸ hp)
  by_cases hyu : y = u
  · exact Or.inr (Or.inl (hyu ▸ hq))
  by_cases hxy : x = y
  · subst y
    obtain ⟨Ω', hΩ'⟩ := S.Ω.exists_isRestriction {x}ᶜ
    let U : Society V E := ⟨S.G, Ω', S.finite_V, S.finite_E, hΩ'.bar_subset.trans S.bar_subset⟩
    have hu : u ∈ Ω'.bar := by
      rw [hΩ'.1]
      exact ⟨hp.1.2.2.1, hp.1.2.1⟩
    have hv : v ∈ Ω'.bar := by
      rw [hΩ'.1]
      exact ⟨hq.1.2.2.1, hq.1.2.1⟩
    have coincides : V(P) ∩ V(Q) = {x} := by
      ext z
      constructor
      · intro hz
        have both := meet hz
        rcases both.1 with rfl | eq
        · exact both.2.elim (fun e => (hUV e).elim) id
        · exact eq
      · rintro rfl
        exact ⟨hp.1.1.right_mem, hq.1.1.right_mem⟩
    have path := hp.1.1.subgraphUnion hq.1.1.symm coincides
    refine Or.inr (Or.inr (Or.inr ⟨U, rfl, hΩ', ⟨⟨path, hUV, hu, hv⟩, ?_⟩⟩))
    rintro z ⟨hz, hbar⟩
    have nox : z ≠ x := (show z ∈ S.Ω.bar ∩ {x}ᶜ from hΩ'.1 ▸ hbar).2
    have old := hΩ'.bar_subset hbar
    rw [vertexSet_subgraphUnion] at hz
    rcases hz with hz | hz
    · exact (hp.2 ⟨hz, old⟩).elim Or.inl (fun e => (nox e).elim)
    · exact (hq.2 ⟨hz, old⟩).elim Or.inr (fun e => (nox e).elim)
  · refine Or.inr (Or.inr (Or.inl (disjoint_left.2 ?_)))
    intro z hz hz'
    obtain ⟨h, h'⟩ := meet ⟨hz, hz'⟩
    rcases h with rfl | rfl
    · exact h'.elim hUV (fun e => hyu e.symm)
    · exact h'.elim hxv hxy

end Paper2.HighTangle
