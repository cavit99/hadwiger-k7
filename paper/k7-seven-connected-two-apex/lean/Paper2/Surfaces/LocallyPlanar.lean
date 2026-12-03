module

public import Paper2.Surfaces.HegdeThomas

/-! Subdivisions, bridges and locally planar extensions in Hegde–Thomas §2. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set GraphMinor

structure GraphWithDisks where
  Vertex : Type
  graph : SimpleGraph Vertex
  disks : Disks graph

def ConformingStep (A B : GraphWithDisks) : Prop :=
  ∃ (v : A.Vertex) (S : Split A.graph v), S.Conforming A.disks ∧
    B = ⟨Option A.Vertex, S.graph, S.disks A.disks⟩

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Each edge is replaced by a path. Distinct edges share only their common
branch vertices, and a branch vertex on a path is an endpoint. -/
structure Subdivision (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V ↪ W
  path : ∀ ⦃u v⦄, G.Adj u v → H.Walk (branch u) (branch v)
  isPath : ∀ ⦃u v⦄ (h : G.Adj u v), (path h).IsPath
  reverse : ∀ ⦃u v⦄ (h : G.Adj u v), (path h.symm) = (path h).reverse
  no_inner_branch : ∀ ⦃u v⦄ (h : G.Adj u v) (x : V),
    branch x ∈ (path h).support → x = u ∨ x = v
  disjoint_paths : ∀ ⦃u v x y⦄ (h : G.Adj u v) (h' : G.Adj x y),
    s(u,v) ≠ s(x,y) → ∀ z ∈ (path h).support, z ∈ (path h').support →
      ∃ a, z = branch a ∧ (a = u ∨ a = v) ∧ (a = x ∨ a = y)

/-- The subdivision image of a subgraph includes its isolated vertices. -/
def Subdivision.image (M : Subdivision G H) (C : G.Subgraph) : H.Subgraph where
  verts := M.branch '' C.verts ∪
    {z | ∃ (u v : V) (h : C.Adj u v), z ∈ (M.path (C.adj_sub h)).support}
  Adj x y := ∃ (u v : V) (h : C.Adj u v), (M.path (C.adj_sub h)).toSubgraph.Adj x y
  adj_sub := fun ⟨_, _, _, h⟩ => Subgraph.adj_sub _ h
  edge_vert := fun ⟨u, v, h, hxy⟩ =>
    Or.inr ⟨u, v, h, (Walk.mem_verts_toSubgraph _).mp (Subgraph.edge_vert _ hxy)⟩
  symm := ⟨fun _ _ ⟨u, v, h, hxy⟩ =>
    ⟨u, v, h, (M.path (C.adj_sub h)).toSubgraph.symm.symm _ _ hxy⟩⟩

/-- A bridge is a single missing edge within the subdivision, or a whole
component off it together with every edge from the component into it. -/
def IsBridge (S B : H.Subgraph) : Prop :=
  (∃ u ∈ S.verts, ∃ v ∈ S.verts, H.Adj u v ∧ ¬ S.Adj u v ∧
    B.verts = {u,v} ∧ ∀ x y, B.Adj x y ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∨
  (∃ C : (delete H S.verts).ConnectedComponent,
    let J := Subtype.val '' C.supp
    B.verts = J ∪ {x ∈ S.verts | ∃ y ∈ J, H.Adj x y} ∧
      ∀ x y, B.Adj x y ↔
        H.Adj x y ∧ (x ∈ J ∧ y ∈ J ∪ S.verts ∨ y ∈ J ∧ x ∈ S.verts))

def BoundsUnboundedFace (C B : H.Subgraph) : Prop :=
  ∃ (P : HP25.PlaneEmbedding B.spanningCoe B.verts) (F : Set ℂ),
    F ∈ P.faces ∧ ¬ Bornology.IsBounded F ∧
      frontier F = ⋃ x, ⋃ y, ⋃ (_ : C.Adj x y), P.line x y

def LocallyPlanar (S : H.Subgraph) (D : Disks H) : Prop :=
  ∃ assign : {B : H.Subgraph // IsBridge S B} → H.Subgraph,
    (∀ B, assign B ∈ D ∧ B.val.verts ∩ S.verts ⊆ (assign B).verts) ∧
    ∀ C ∈ D, BoundsUnboundedFace C (C ⊔ ⨆ B, ⨆ (_ : assign B = C), B.val)

def HasLocallyPlanarExtension (D : Disks G) (H : SimpleGraph W) : Prop :=
  ∃ A : GraphWithDisks,
    Relation.ReflTransGen ConformingStep ⟨V, G, D⟩ A ∧
    ∃ M : Subdivision A.graph H,
      LocallyPlanar (M.image ⊤) (M.image '' A.disks)

end Paper2.Surfaces.HegdeThomas
