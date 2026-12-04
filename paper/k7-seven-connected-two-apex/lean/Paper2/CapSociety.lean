module

public import Paper2.KNTWSections

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

/-- The boundary vertices of an exterior society, in cyclic order. -/
structure DiscSociety (G : SimpleGraph V) (k : ℕ) where
  boundary : Fin k ↪ V

namespace DiscSociety

variable (S : DiscSociety G k)

def Rural : Prop :=
  ∃ E : HP25.PlaneEmbedding G univ, E.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
    ClockwiseCircleOrder 1 (E.pt ∘ S.boundary)

/-- A cross uses four alternating boundary vertices. Both paths avoid
all other boundary vertices in their interiors. -/
def HasCross : Prop :=
  ∃ (a b c d : Fin k) (p : G.Walk (S.boundary a) (S.boundary c))
      (q : G.Walk (S.boundary b) (S.boundary d)),
    a < b ∧ b < c ∧ c < d ∧ p.IsPath ∧ q.IsPath ∧
    Disjoint (walkVertices p) (walkVertices q) ∧
    (∀ x ∈ p.support, x ≠ S.boundary a → x ≠ S.boundary c → x ∉ range S.boundary) ∧
    ∀ x ∈ q.support, x ≠ S.boundary b → x ≠ S.boundary d → x ∉ range S.boundary

def FourConnected : Prop :=
  ∀ Z : Set V, Z.ncard ≤ 3 → ∀ C : (G.induce Zᶜ).ConnectedComponent,
    ∃ x ∈ C.supp, x.val ∈ range S.boundary

end DiscSociety

/-- KNTW Theorem 2.5, with the no-cross premise moved to a positive
disjunction. The exterior boundary is the only distinguished set. -/
def KNTWbdtw_2_5 : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} (S : DiscSociety G k),
    S.FourConnected → S.Rural ∨ S.HasCross

theorem DiscSociety.cross_of_nonrural [Finite V] (input : KNTWbdtw_2_5)
    (S : DiscSociety G k) (hS : S.FourConnected) (h : ¬ S.Rural) :
    S.HasCross :=
  (input S hS).resolve_left h

/-- The exterior society inherits relative four-connectivity from a
four-connected host. Removing three vertices leaves a surviving
boundary vertex, and an exterior component avoiding all boundary
vertices cannot leave the exterior. -/
theorem DiscSociety.fourConnected_of_exterior [Finite V] (hG : IsKConnected 4 G)
    {outside : Set V} (S : DiscSociety (G.induce outside) k) (hk : 4 ≤ k)
    (no_exit : ∀ ⦃u : outside⦄ ⦃v : V⦄,
      u ∉ range S.boundary → G.Adj u.val v → v ∈ outside) :
    S.FourConnected := by
  intro Z hZ C
  by_contra! hn
  let cast := fun u : outside => u.val
  let A : Set V := cast '' (Subtype.val '' C.supp)
  let cut : Set V := cast '' Z
  have hA : A.Nonempty := by
    obtain ⟨w, hw⟩ := C.nonempty_supp
    exact ⟨w.val.val, w.val, ⟨w, hw, rfl⟩, rfl⟩
  have outside_cut : (range S.boundary \ Z).Nonempty := by
    by_contra hno
    have sub : range S.boundary ⊆ Z := fun x hx => Classical.byContradiction fun hn => hno ⟨x, hx, hn⟩
    have he := Set.ncard_le_ncard sub
    rw [Set.ncard_range_of_injective S.boundary.injective, Nat.card_fin] at he
    omega
  obtain ⟨v, hv, hvZ⟩ := outside_cut
  let B := (A ∪ cut)ᶜ
  have hB : B.Nonempty := by
    refine ⟨v.val, ?_⟩
    rintro (ha | hz)
    · obtain ⟨w, ⟨x, hx, rfl⟩, he⟩ := ha
      have eq : x.val = v := Subtype.ext he
      exact hn x hx (eq.symm ▸ hv)
    · obtain ⟨w, hw, he⟩ := hz
      exact hvZ (Subtype.ext he ▸ hw)
  have closed (x : V) (hx : x ∈ A) (y : V) (hxy : G.Adj x y) : y ∈ A ∪ cut := by
    obtain ⟨u, ⟨w, hw, rfl⟩, rfl⟩ := hx
    have hy := no_exit (hn w hw) hxy
    let y' : outside := ⟨y, hy⟩
    by_cases z : y' ∈ Z
    · exact Or.inr ⟨y', z, rfl⟩
    · let w' : ↥Zᶜ := ⟨y', z⟩
      exact Or.inl ⟨y', ⟨w', C.mem_supp_of_adj_mem_supp hw hxy, rfl⟩, rfl⟩
  have hsep := hG.2 A B hA hB
    (Set.disjoint_left.2 (fun _ ha hb => hb (Or.inl ha)))
    (fun x hx y hy e => hy (closed x hx y e))
  have hsub : (A ∪ B)ᶜ ⊆ cut := by
    intro v hv
    by_contra h
    exact hv (Or.inr (fun he => he.elim (fun ha => hv (Or.inl ha)) h))
  have hcut : cut.ncard ≤ 3 := by
    rw [Set.ncard_image_of_injective Z (show Function.Injective cast from Subtype.val_injective)]
    exact hZ
  have hcc := hsep.trans (Set.ncard_le_ncard hsub)
  omega

end Paper2
