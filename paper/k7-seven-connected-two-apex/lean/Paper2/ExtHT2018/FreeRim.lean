module

public import Paper2.ExtHT2018.RimIntervals

/-! Free crosses on triangular rims of arbitrary length. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {G : SimpleGraph V}

/-- A free cross on a subdivided facial triangle gives a complete minor of
order seven in the presence of an escape past the three triangle roots.
The rim is indexed from the escape foot. Its three branch vertices occur
at positions `a`, `b`, and `c`, and freedom is expressed relative to the
three resulting segments. -/
theorem fixed_mesh_K7_of_free_triangular_cross
    (M : Subdivision (kleinMesh 4) G) {C : (kleinMesh 4).Subgraph}
    (hC : C ∈ TriangularDisks (kleinMesh 4)) {K : G.Subgraph}
    (hCK : M.image C ≤ K) (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image C).verts)
    {n : ℕ} (f : Fin n ↪ V) (hRange : range f = (M.image C).verts)
    (hstep : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j))
    (hclose : ∀ i j : Fin n, i.val + 1 = n → j.val = 0 → G.Adj (f i) (f j))
    {a b c d : Fin n} (hd : d.val = 0) (ha : 0 < a.val) (hab : a < b) (hbc : b < c)
    {a₀ b₀ c₀ : C.verts}
    (ha₀ : f a = M.branch a₀.val) (hb₀ : f b = M.branch b₀.val) (hc₀ : f c = M.branch c₀.val)
    {i j k l : Fin n} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hFirst : ∀ s, ¬ (onRimSegment a.val b.val c.val i.val s ∧
      onRimSegment a.val b.val c.val k.val s))
    (hSecond : ∀ s, ¬ (onRimSegment a.val b.val c.val j.val s ∧
      onRimSegment a.val b.val c.val l.val s))
    (hEach : ∀ s, inRimSegment a.val b.val c.val i.val s ∨
      inRimSegment a.val b.val c.val j.val s ∨ inRimSegment a.val b.val c.val k.val s ∨
      inRimSegment a.val b.val c.val l.val s)
    (p : G.Walk (f i) (f k)) (q : G.Walk (f j) (f l)) (hp : p.IsPath) (hq : q.IsPath)
    (hpK : ∀ x ∈ p.support, x ∈ K.verts) (hqK : ∀ x ∈ q.support, x ∈ K.verts)
    (hpmeet : ∀ x ∈ p.support, x ∈ range f → x = f i ∨ x = f k)
    (hqmeet : ∀ x ∈ q.support, x ∈ range f → x = f j ∨ x = f l)
    (hdj : p.support.Disjoint q.support)
    {y : V} (hy : y ∈ (M.image ⊤).verts \ (M.image C).verts) (e : G.Walk (f d) y)
    (he : ∀ x ∈ e.support, x ∈ K.verts ∨ x ∈ (M.image ⊤).verts → x = f d ∨ x = y) :
    HasK7Minor G := by
  classical
  have ha₁ : a₀ ≠ b₀ := fun e => hab.ne (f.injective (ha₀.trans ((congrArg (fun z : C.verts => M.branch z.val) e).trans hb₀.symm)))
  have ha₂ : a₀ ≠ c₀ := fun e => (hab.trans hbc).ne
    (f.injective (ha₀.trans ((congrArg (fun z : C.verts => M.branch z.val) e).trans hc₀.symm)))
  have hb₁ : b₀ ≠ c₀ := fun e => hbc.ne (f.injective (hb₀.trans ((congrArg (fun z : C.verts => M.branch z.val) e).trans hc₀.symm)))
  have hAll (x : C.verts) : x = a₀ ∨ x = b₀ ∨ x = c₀ := by
    have hVA : Set.univ = ({a₀, b₀, c₀} : Set C.verts) := by
      symm
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ]
      change C.verts.ncard ≤ _
      rw [hC.2.1]
      have h₁ : a₀ ∉ ({b₀, c₀} : Set _) := by rintro (h | h); exact ha₁ h; exact ha₂ h
      have h₂ : b₀ ∉ ({c₀} : Set _) := hb₁
      rw [Set.ncard_insert_of_notMem h₁, Set.ncard_insert_of_notMem h₂, Set.ncard_singleton]
    have hx : x ∈ ({a₀, b₀, c₀} : Set C.verts) := hVA ▸ Set.mem_univ x
    exact hx
  let label : Option C.verts → Fin 4
    | none => 0
    | some x => if x = a₀ then 1 else if x = b₀ then 2 else 3
  have hlabelA : label (some a₀) = 1 := by simp [label]
  have hlabelB : label (some b₀) = 2 := by simp [label, ha₁.symm]
  have hlabelC : label (some c₀) = 3 := by simp [label, ha₂.symm, hb₁.symm]
  have hlabel_inj : Function.Injective label := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        rcases hAll y with rfl | rfl | rfl <;> simp [label, ha₁.symm, ha₂.symm, hb₁.symm] at h
    | some x =>
      cases y with
      | none =>
        rcases hAll x with rfl | rfl | rfl <;> simp [label, ha₁.symm, ha₂.symm, hb₁.symm] at h
      | some y =>
        rcases hAll x with rfl | rfl | rfl <;> rcases hAll y with rfl | rfl | rfl <;>
          simp [label, ha₁.symm, ha₂.symm, hb₁.symm] at h ⊢
  obtain ⟨r, t, u, v, hr, ht, hu, hv, hn, hA, hB, hC', hcase⟩ :=
    free_triangular_cross_interval_bounds ha hab hbc c.isLt hij hjk hkl l.isLt hFirst hSecond hEach
  have build {i₀ j₀ k₀ l₀ : Fin n} (hI : r ≤ i₀.val ∧ i₀.val < t) (hJ : t ≤ j₀.val ∧ j₀.val < u)
      (hK : u ≤ k₀.val ∧ k₀.val < v) (hL : l₀.val < r ∨ v ≤ l₀.val)
      (P : G.Walk (f i₀) (f k₀)) (Q : G.Walk (f j₀) (f l₀)) (hP : P.IsPath) (hQ : Q.IsPath)
      (hPK : ∀ x ∈ P.support, x ∈ K.verts) (hQK : ∀ x ∈ Q.support, x ∈ K.verts)
      (hPmeet : ∀ x ∈ P.support, x ∈ range f → x = f i₀ ∨ x = f k₀)
      (hQmeet : ∀ x ∈ Q.support, x ∈ range f → x = f j₀ ∨ x = f l₀)
      (hPQ : P.support.Disjoint Q.support) : HasK7Minor G := by
    obtain ⟨L, hLsub, hL₀, hL₁, hL₂, hL₃⟩ :=
      exists_minorModel_of_rim_intervals f hstep hclose hr ht hu hv hn hI hJ hK hL P Q hP hQ hPmeet hQmeet hPQ
    let N : MinorModel (⊤ : SimpleGraph (Option C.verts)) G := {
      bag := fun i => L.bag (label i)
      connected := fun i => L.connected (label i)
      disjoint := fun _ _ h => L.disjoint (hlabel_inj.ne h)
      contact := fun _ _ h => L.contact (hlabel_inj.ne h) }
    have hK' (i : Option C.verts) : N.bag i ⊆ K.verts := by
      intro x hx
      rcases hLsub _ hx with (hf | hp) | hq
      · exact hCK.1 (hRange ▸ hf)
      · exact hPK _ hp
      · exact hQK _ hq
    have hroots (i : C.verts) : M.branch i.val ∈ N.bag (some i) := by
      change M.branch i.val ∈ L.bag (label (some i))
      rcases hAll i with rfl | rfl | rfl
      · exact ha₀ ▸ hlabelA.symm ▸ hL₁ a hA.1 hA.2
      · exact hb₀ ▸ hlabelB.symm ▸ hL₂ b hB.1 hB.2
      · exact hc₀ ▸ hlabelC.symm ▸ hL₃ c hC'.1 hC'.2
    have hroot₀ : f d ∈ N.bag none := hL₀ d (Or.inl (by omega))
    exact fixed_mesh_K7_of_rooted_rim_model M hC hkiss N hK' hroots hroot₀ hy e he
  have revMeet {x y : V} {P : G.Walk x y}
      (h : ∀ z ∈ P.support, z ∈ range f → z = x ∨ z = y) :
      ∀ z ∈ P.reverse.support, z ∈ range f → z = y ∨ z = x :=
    fun z hz hr => (h z (by simpa only [Walk.support_reverse, List.mem_reverse] using hz) hr).symm
  rcases hcase with ⟨hI, hK, ⟨hJ,hL⟩ | ⟨hL,hJ⟩⟩ | ⟨hJ, hL, ⟨hI,hK⟩ | ⟨hK,hI⟩⟩
  · exact build hI hJ hK hL p q hp hq hpK hqK hpmeet hqmeet hdj
  · exact build hI hL hK hJ p q.reverse hp hq.reverse hpK
      (fun x hx => hqK x (by simpa using hx)) hpmeet (revMeet hqmeet)
      (fun x hx hy => hdj hx (by simpa using hy))
  · exact build hJ hI hL hK q p hq hp hqK hpK hqmeet hpmeet hdj.symm
  · exact build hJ hK hL hI q p.reverse hq hp.reverse hqK
      (fun x hx => hpK x (by simpa using hx)) hqmeet (revMeet hpmeet)
      (fun x hx hy => hdj (by simpa using hy) hx)

end Paper2.Surfaces.KleinSquareMesh
