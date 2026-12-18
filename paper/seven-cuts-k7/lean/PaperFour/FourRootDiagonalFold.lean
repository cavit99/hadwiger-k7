import PaperFour

namespace PaperFour.FourRootDiagonalFold
open C21 C21.Graph Finset
open scoped Classical
private theorem diagonal_project {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W)
    (hf : ∀ u v, G.Adj u v → f u ≠ f v → H.Adj (f u) (f v))
    {a b : V} (p : G.Walk a b) :
    ∃ r : H.Walk (f a) (f b), ∀ w ∈ r.support, ∃ u ∈ p.support, f u = w := by
  classical
  induction p with
  | @nil u =>
      refine ⟨.nil, ?_⟩
      intro w hw
      change w ∈ [f u] at hw
      have he : w = f u := by simpa using hw
      refine ⟨u, ?_, he.symm⟩
      change u ∈ [u]
      simp
  | @cons u v t e p ih =>
      obtain ⟨r, hr⟩ := ih
      by_cases h : f u = f v
      · rw [h]
        refine ⟨r, ?_⟩
        intro w hw
        obtain ⟨z, hz, he⟩ := hr w hw
        refine ⟨z, ?_, he⟩
        change z ∈ u :: p.support
        exact List.mem_cons.mpr (Or.inr hz)
      · refine ⟨.cons (hf u v e h) r, ?_⟩
        intro w hw
        change w ∈ f u :: r.support at hw
        rcases List.mem_cons.mp hw with he | hw
        · refine ⟨u, ?_, he.symm⟩
          change u ∈ u :: p.support
          exact List.mem_cons.mpr (Or.inl rfl)
        · obtain ⟨z, hz, he⟩ := hr w hw
          refine ⟨z, ?_, he⟩
          change z ∈ u :: p.support
          exact List.mem_cons.mpr (Or.inr hz)

private theorem diagonal_suffix {W : Type} {H : SimpleGraph W} {x a b : W}
    (p : H.Walk a b) :
    x ∈ p.support → p.support.Nodup →
      ∃ r : H.Walk x b, r.support.Nodup ∧ ∀ w ∈ r.support, w ∈ p.support := by
  induction p with
  | @nil u =>
      intro hx hn
      change x ∈ [u] at hx
      have he : x = u := by simpa using hx
      subst x
      exact ⟨.nil, hn, fun _ hw => hw⟩
  | @cons u v t e p ih =>
      intro hx hn
      change x ∈ u :: p.support at hx
      rcases List.mem_cons.mp hx with he | hx
      · subst x
        exact ⟨.cons e p, hn, fun _ hw => hw⟩
      · change (u :: p.support).Nodup at hn
        obtain ⟨r, hr, hs⟩ := ih hx (List.nodup_cons.mp hn).2
        refine ⟨r, hr, ?_⟩
        intro w hw
        change w ∈ u :: p.support
        exact List.mem_cons.mpr (Or.inr (hs w hw))

private theorem diagonal_erase {W : Type} {H : SimpleGraph W} {a b : W}
    (p : H.Walk a b) :
    ∃ r : H.Walk a b, r.support.Nodup ∧ ∀ w ∈ r.support, w ∈ p.support := by
  classical
  induction p with
  | @nil u =>
      refine ⟨.nil, ?_, fun _ hw => hw⟩
      change ([u] : List W).Nodup
      simp
  | @cons u v t e p ih =>
      obtain ⟨r, hr, hs⟩ := ih
      by_cases hu : u ∈ r.support
      · obtain ⟨s, hn, hsr⟩ := diagonal_suffix r hu hr
        refine ⟨s, hn, ?_⟩
        intro w hw
        change w ∈ u :: p.support
        exact List.mem_cons.mpr (Or.inr (hs w (hsr w hw)))
      · refine ⟨.cons e r, ?_, ?_⟩
        · change (u :: r.support).Nodup
          exact List.nodup_cons.mpr ⟨hu, hr⟩
        · intro w hw
          change w ∈ u :: r.support at hw
          change w ∈ u :: p.support
          rcases List.mem_cons.mp hw with he | hw
          · exact List.mem_cons.mpr (Or.inl he)
          · exact List.mem_cons.mpr (Or.inr (hs w hw))

theorem four_root_diagonal_fold : ∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) (a b c d : V) (P : G.Walk a c) (Q : G.Walk b d), (∀ u v, G.Adj u v → f u ≠ f v → H.Adj (f u) (f v)) → (∀ u ∈ P.support, ∀ v ∈ Q.support, f u ≠ f v) → ∃ (R : H.Walk (f a) (f c)) (S : H.Walk (f b) (f d)), R.IsPath ∧ S.IsPath ∧ (∀ w ∈ R.support, ∃ u ∈ P.support, f u = w) ∧ (∀ w ∈ S.support, ∃ v ∈ Q.support, f v = w) ∧ (∀ w ∈ R.support, w ∉ S.support) := by
  intro V W G H f a b c d P Q hf hcross
  obtain ⟨p, hp⟩ := diagonal_project f hf P
  obtain ⟨q, hq⟩ := diagonal_project f hf Q
  obtain ⟨R, hRn, hRp⟩ := diagonal_erase p
  obtain ⟨S, hSn, hSq⟩ := diagonal_erase q
  have hR : R.IsPath := by
    first
    | exact hRn
    | exact ⟨hRn⟩
    | simpa only [SimpleGraph.Walk.isPath_def] using hRn
  have hS : S.IsPath := by
    first
    | exact hSn
    | exact ⟨hSn⟩
    | simpa only [SimpleGraph.Walk.isPath_def] using hSn
  have hRP : ∀ w ∈ R.support, ∃ u ∈ P.support, f u = w :=
    fun w hw => hp w (hRp w hw)
  have hSQ : ∀ w ∈ S.support, ∃ v ∈ Q.support, f v = w :=
    fun w hw => hq w (hSq w hw)
  refine ⟨R, S, hR, hS, hRP, hSQ, ?_⟩
  intro w hwR hwS
  obtain ⟨u, hu, heu⟩ := hRP w hwR
  obtain ⟨v, hv, hev⟩ := hSQ w hwS
  exact hcross u hu v hv (heu.trans hev.symm)

end PaperFour.FourRootDiagonalFold

#print axioms PaperFour.FourRootDiagonalFold.four_root_diagonal_fold
