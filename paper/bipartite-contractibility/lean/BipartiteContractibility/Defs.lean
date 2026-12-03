import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! Schemes and rooted minor models in finite simple graphs. -/

namespace BipartiteContractibility

open SimpleGraph

universe u v w
variable {T : Type u} {V : Type v} {W : Type w}

/-- Connectivity using only vertices in the given set. -/
def ConnectedIn (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ ⦃u v⦄, u ∈ C → v ∈ C → ∃ p : G.Walk u v, ∀ z ∈ p.support, z ∈ C

def IntrinsicRadiusLE (G : SimpleGraph V) (C : Set V) (root : V) (n : ℕ) : Prop :=
  ∀ v ∈ C, ∃ p : G.Walk root v, p.length ≤ n ∧ ∀ z ∈ p.support, z ∈ C

structure MinorModel (H : SimpleGraph T) (G : SimpleGraph V) where
  bag : T → Set V
  nonempty : ∀ i, (bag i).Nonempty
  connected : ∀ i, ConnectedIn G (bag i)
  disjoint : Pairwise (fun i j => Disjoint (bag i) (bag j))
  adjacent : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y

structure RootedModel (H : SimpleGraph T) (G : SimpleGraph V) (r : T ↪ V)
    extends MinorModel H G where
  root_mem : ∀ i, r i ∈ bag i

/-- A minor model together with the location of each prescribed root. -/
structure RootPreservingMinor (G : SimpleGraph V) (Q : SimpleGraph W)
    (r : T ↪ V) (q : T ↪ W) extends MinorModel Q G where
  root_mem : ∀ i, r i ∈ bag (q i)

/-- Paths are supplied in both orientations. One path per unordered edge
suffices, by supplying its reversal in the other orientation. -/
structure Scheme (H : SimpleGraph T) (G : SimpleGraph V) (r : T ↪ V) where
  path : ∀ ⦃i j⦄, H.Adj i j → G.Walk (r i) (r j)
  isPath : ∀ ⦃i j⦄ (h : H.Adj i j), (path h).IsPath
  root_ends : ∀ ⦃i j k⦄ (h : H.Adj i j), r k ∈ (path h).support → k = i ∨ k = j
  common_end : ∀ v, (∃ (i j : T) (h : H.Adj i j), v ∈ (path h).support) →
    ∃ k, ∀ i j (h : H.Adj i j), v ∈ (path h).support → k = i ∨ k = j

def Bipartition (H : SimpleGraph T) (side : T → Bool) : Prop :=
  ∀ ⦃i j⦄, H.Adj i j → side i ≠ side j

/-- An endpoint colouring with one specified root of each colour. -/
structure EndpointColouring (H : SimpleGraph T) (G : SimpleGraph V) (r : T ↪ V) where
  colour : V → T
  proper : ∀ ⦃x y⦄, G.Adj x y → colour x ≠ colour y
  root_colour : ∀ i, colour (r i) = i
  joins : ∀ ⦃i j⦄, H.Adj i j →
    ∃ p : G.Walk (r i) (r j), ∀ x ∈ p.support, colour x = i ∨ colour x = j

/-- Contractibility in finite hosts at universe level `v`. -/
def Contractible (H : SimpleGraph T) : Prop :=
  ∀ {V : Type v} [Finite V] {G : SimpleGraph V} {r : T ↪ V},
    Scheme H G r → Nonempty (RootedModel H G r)

/-- Kriesell and Mohr's property (*). -/
def PropertyStar (H : SimpleGraph T) : Prop :=
  ∀ {V : Type v} [Finite V] {G : SimpleGraph V} {r : T ↪ V},
    EndpointColouring H G r → Nonempty (RootedModel H G r)

theorem ConnectedIn.of_root {G : SimpleGraph V} {C : Set V} {r : V}
    (h : ∀ v ∈ C, ∃ p : G.Walk r v, ∀ z ∈ p.support, z ∈ C) : ConnectedIn G C := by
  intro x y hx hy
  obtain ⟨p, hp⟩ := h x hx
  obtain ⟨q, hq⟩ := h y hy
  refine ⟨p.reverse.append q, ?_⟩
  intro z hz
  rcases (Walk.mem_support_append_iff p.reverse q).mp hz with hz | hz
  · exact hp z (by simpa using hz)
  · exact hq z hz

theorem IntrinsicRadiusLE.connected {G : SimpleGraph V} {C : Set V} {r : V} {n : ℕ}
    (h : IntrinsicRadiusLE G C r n) : ConnectedIn G C :=
  ConnectedIn.of_root fun v hv => let ⟨p, _, hp⟩ := h v hv; ⟨p, hp⟩

/-- Choose an endpoint colour for every vertex used by the scheme or a root. -/
theorem Scheme.exists_colourOn {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) :
    ∃ f : {x // x ∈ Set.range r ∨
        ∃ (i j : T) (h : H.Adj i j), x ∈ (s.path h).support} → T,
      (∀ i, f ⟨r i, Or.inl ⟨i, rfl⟩⟩ = i) ∧
      ∀ i j (h : H.Adj i j) (x : V) (hx : x ∈ (s.path h).support),
        f ⟨x, Or.inr ⟨i, j, h, hx⟩⟩ = i ∨ f ⟨x, Or.inr ⟨i, j, h, hx⟩⟩ = j := by
  classical
  have hex (x : {x // x ∈ Set.range r ∨
        ∃ (i j : T) (h : H.Adj i j), x ∈ (s.path h).support}) :
      ∃ k, (∀ i, r i = x → k = i) ∧
        ∀ i j (h : H.Adj i j), x.val ∈ (s.path h).support → k = i ∨ k = j := by
    by_cases hr : x.val ∈ Set.range r
    · obtain ⟨k, hk⟩ := hr
      exact ⟨k, fun i hi => r.injective (hk.trans hi.symm),
        fun i j h hx => s.root_ends h (hk.symm ▸ hx)⟩
    · obtain ⟨k, hk⟩ := s.common_end x (x.property.resolve_left hr)
      exact ⟨k, fun i hi => (hr ⟨i, hi⟩).elim, hk⟩
  choose f hfroot hfpath using hex
  exact ⟨f, fun i => hfroot _ i rfl, fun i j h x hx => hfpath ⟨x, Or.inr ⟨i,j,h,hx⟩⟩ i j h hx⟩

noncomputable def EndpointColouring.scheme {H : SimpleGraph T} {G : SimpleGraph V}
    {r : T ↪ V} (c : EndpointColouring H G r) : Scheme H G r := by
  classical
  let p := fun i j (h : H.Adj i j) => (c.joins h).choose.toPath
  have coloured : ∀ i j (h : H.Adj i j) (x : V),
      x ∈ (p i j h).1.support → c.colour x = i ∨ c.colour x = j :=
    fun _ _ h x hx => (c.joins h).choose_spec x (Walk.support_toPath_subset _ hx)
  exact {
    path := fun {_ _} h => (p _ _ h).1
    isPath := fun {_ _} h => (p _ _ h).2
    root_ends := fun {_ _ k} h hx => by simpa [c.root_colour] using coloured _ _ h (r k) hx
    common_end := fun x _ => ⟨c.colour x, fun i j h hx => coloured i j h x hx⟩ }

end BipartiteContractibility
