module

public import Paper2.ExtHT2018.Subdivision

/-! Replacing one segment by a host path with the same ends. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

section

variable (M : Subdivision F G) {a b : U}
variable (p : G.Walk (M.branch a) (M.branch b))

private noncomputable def replacingPath {u v : U} (h : F.Adj u v) :
    G.Walk (M.branch u) (M.branch v) := by
  classical
  exact if e : u = a ∧ v = b then p.copy (congrArg M.branch e.1.symm) (congrArg M.branch e.2.symm)
    else if e : u = b ∧ v = a then p.reverse.copy (congrArg M.branch e.1.symm) (congrArg M.branch e.2.symm)
    else M.path h

private theorem replacingPath_eq_of_ne {u v : U} (h : F.Adj u v) (he : s(u, v) ≠ s(a, b)) :
    replacingPath M p h = M.path h := by
  have h₁ : ¬ (u = a ∧ v = b) := fun h => he (Sym2.eq_iff.mpr (Or.inl h))
  have h₂ : ¬ (u = b ∧ v = a) := fun h => he (Sym2.eq_iff.mpr (Or.inr h))
  simp [replacingPath, h₁, h₂]

private theorem replacingPath_forward (hab : F.Adj a b) : replacingPath M p hab = p := by
  simp [replacingPath]

private theorem replacingPath_backward (hab : F.Adj a b) : replacingPath M p hab.symm = p.reverse := by
  simp [replacingPath, hab.ne, hab.ne.symm]

private theorem support_replacingPath {u v : U} (h : F.Adj u v) (he : s(u, v) = s(a, b)) :
    x ∈ (replacingPath M p h).support ↔ x ∈ p.support := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [replacingPath_forward]
  · rw [replacingPath_backward M p h.symm, Walk.support_reverse, List.mem_reverse]

/-- Replace one segment by a path which meets the old subdivision only
at the two retained branch vertices. All other segment paths survive. -/
theorem exists_replaceSegment (hab : F.Adj a b) (hp : p.IsPath)
    (havoid : ∀ x ∈ p.support, x ∈ (M.image ⊤).verts → x = M.branch a ∨ x = M.branch b) :
    ∃ N : Subdivision F G, N.branch = M.branch ∧
      ∀ ⦃u v⦄ (h : F.Adj u v) (x : V), x ∈ (N.path h).support ↔
        (s(u, v) = s(a, b) ∧ x ∈ p.support) ∨
          (s(u, v) ≠ s(a, b) ∧ x ∈ (M.path h).support) := by
  classical
  have hpath {u v : U} (h : F.Adj u v) : (replacingPath M p h).IsPath := by
    by_cases he : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa only [replacingPath_forward] using hp
      · simpa only [replacingPath_backward M p h.symm] using hp.reverse
    · simpa only [replacingPath_eq_of_ne M p h he] using M.isPath h
  have branch_mem (u : U) : M.branch u ∈ (M.image ⊤).verts := Or.inl ⟨u, trivial, rfl⟩
  let N : Subdivision F G := {
    branch := M.branch
    path := fun {_ _} h => replacingPath M p h
    isPath := fun {_ _} h => hpath h
    reverse := by
      intro u v h
      by_cases he : s(u, v) = s(a, b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [replacingPath_backward M p h, replacingPath_forward M p h]
        · rw [replacingPath_forward, replacingPath_backward M p h.symm, Walk.reverse_reverse]
      · have he' : s(v, u) ≠ s(a, b) := fun h => he (Sym2.eq_swap.trans h)
        rw [replacingPath_eq_of_ne M p h he, replacingPath_eq_of_ne M p h.symm he']
        exact M.reverse h
    no_inner_branch := by
      intro u v h w hw
      by_cases he : s(u, v) = s(a, b)
      · have he' := havoid _ ((support_replacingPath M p h he).mp hw) (branch_mem w)
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact he'.imp (fun h => M.branch.injective h) (fun h => M.branch.injective h)
        · exact he'.symm.imp (fun h => M.branch.injective h) (fun h => M.branch.injective h)
      · rw [replacingPath_eq_of_ne M p h he] at hw
        exact M.no_inner_branch h w hw
    disjoint_paths := by
      intro u v w z h h' hne x hx hy
      have contact {i j k l : U} (hij : F.Adj i j) (hkl : F.Adj k l)
          (he : s(i, j) = s(a, b)) (hs : s(k, l) ≠ s(a, b))
          (hx : x ∈ (replacingPath M p hij).support) (hy : x ∈ (replacingPath M p hkl).support) :
          ∃ t, x = M.branch t ∧ (t = i ∨ t = j) ∧ (t = k ∨ t = l) := by
        rw [replacingPath_eq_of_ne M p hkl hs] at hy
        have hxM : x ∈ (M.image ⊤).verts := Or.inr ⟨k, l, hkl, hy⟩
        have hends := havoid x ((support_replacingPath M p hij he).mp hx) hxM
        have hpos : x = M.branch i ∨ x = M.branch j := by
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hends
          · exact hends.symm
        rcases hpos with rfl | rfl
        · exact ⟨i, rfl, Or.inl rfl, M.no_inner_branch hkl i hy⟩
        · exact ⟨j, rfl, Or.inr rfl, M.no_inner_branch hkl j hy⟩
      by_cases he : s(u, v) = s(a, b)
      · exact contact h h' he (fun q => hne (he.trans q.symm)) hx hy
      · by_cases he' : s(w, z) = s(a, b)
        · obtain ⟨t, ht, h₁, h₂⟩ := contact h' h he' he hy hx
          exact ⟨t, ht, h₂, h₁⟩
        · rw [replacingPath_eq_of_ne M p h he] at hx
          rw [replacingPath_eq_of_ne M p h' he'] at hy
          exact M.disjoint_paths h h' hne x hx hy }
  refine ⟨N, rfl, ?_⟩
  intro u v h x
  change x ∈ (replacingPath M p h).support ↔ _
  by_cases he : s(u, v) = s(a, b)
  · simpa [he] using (support_replacingPath M p h (x := x) he)
  · simp [he, replacingPath_eq_of_ne M p h he]

end

end Paper2.Surfaces.HegdeThomas.Subdivision
