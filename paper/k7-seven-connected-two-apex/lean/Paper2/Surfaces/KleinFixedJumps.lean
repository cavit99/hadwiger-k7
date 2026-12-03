module

public import Paper2.Surfaces.HegdeThomas
public import Paper2.Surfaces.TemplateCompletion
import Paper2.Elementary

/-! Three spanning models of the one-edge-deleted clique suffice for all
jumps on the first Klein mesh. Finite checks verify the models, the mesh
symmetries and the coverage of the nonedges. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set Function

def fixedMeshGraph : SimpleGraph (Fin 32) := (kleinMesh 4).comap meshVertex

instance : DecidableRel fixedMeshGraph.Adj := fun x y =>
  inferInstanceAs (Decidable ((kleinMesh 4).Adj (meshVertex x) (meshVertex y)))

def fixedMeshNumbering : Fin 32 ≃ Fin 4 × Fin 8 where
  toFun := meshVertex
  invFun := fun (x,y) => ⟨4*y.val+x.val, by have := x.isLt; have := y.isLt; omega⟩
  left_inv := by decide
  right_inv := by decide

private instance : DecidableRel kleinMissing.Adj :=
  inferInstanceAs (DecidableRel (fromRel (fun u v : Fin 7 => u < v ∧ (u,v) ≠ (0,1))).Adj)

def fixedMeshGenerator : Fin 3 → Fin 32 → Fin 32 :=
  ![![0,1,2,3,31,30,29,28,24,27,26,25,23,22,21,20,16,19,18,17,15,14,13,12,8,11,10,9,7,6,5,4],
    ![2,1,0,3,5,4,7,6,10,9,8,11,13,12,15,14,18,17,16,19,21,20,23,22,26,25,24,27,29,28,31,30],
    ![8,9,10,11,4,5,6,7,0,1,2,3,31,30,29,28,24,27,26,25,23,22,21,20,16,19,18,17,15,14,13,12]]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem generator_injective : ∀ i : Fin 3, Function.Injective (fixedMeshGenerator i) := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem generator_preserves : ∀ (i : Fin 3) (x y : Fin 32),
    fixedMeshGraph.Adj (fixedMeshGenerator i x) (fixedMeshGenerator i y) ↔ fixedMeshGraph.Adj x y := by decide

def fixedMeshRotation : Fin 32 → Fin 32 := fixedMeshGenerator 2 ∘ fixedMeshGenerator 0

def fixedMeshSymmetry (k : Fin 8) (a b : Bool) : Fin 32 → Fin 32 :=
  (if b then fixedMeshGenerator 1 else id) ∘ (if a then fixedMeshGenerator 0 else id) ∘ fixedMeshRotation^[k.val]

theorem fixedMeshSymmetry_injective (k : Fin 8) (a b : Bool) :
    Function.Injective (fixedMeshSymmetry k a b) := by
  have hrot : Function.Injective fixedMeshRotation := (generator_injective 2).comp (generator_injective 0)
  have h (i : Fin 3) (s : Bool) : Function.Injective (if s then fixedMeshGenerator i else id) := by
    cases s
    · exact Function.injective_id
    · exact generator_injective i
  exact (h 1 b).comp ((h 0 a).comp (hrot.iterate k.val))

theorem fixedMeshSymmetry_preserves (k : Fin 8) (a b : Bool) (x y : Fin 32) :
    fixedMeshGraph.Adj (fixedMeshSymmetry k a b x) (fixedMeshSymmetry k a b y) ↔ fixedMeshGraph.Adj x y := by
  have hrot (n : ℕ) : fixedMeshGraph.Adj (fixedMeshRotation^[n] x) (fixedMeshRotation^[n] y) ↔ fixedMeshGraph.Adj x y := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simpa only [fixedMeshRotation,Function.comp_apply,generator_preserves] using ih
  have h (i : Fin 3) (s : Bool) (p q : Fin 32) :
      fixedMeshGraph.Adj ((if s then fixedMeshGenerator i else id) p) ((if s then fixedMeshGenerator i else id) q) ↔
        fixedMeshGraph.Adj p q := by
    cases s
    · rfl
    · exact generator_preserves i p q
  simp only [fixedMeshSymmetry,Function.comp_apply,h,hrot]

/-- The permutations used for the finite enlargement checks are graph
automorphisms of the row-major mesh. -/
noncomputable def fixedMeshAutomorphism (k : Fin 8) (a b : Bool) : fixedMeshGraph ≃g fixedMeshGraph :=
  ⟨Equiv.ofBijective (fixedMeshSymmetry k a b)
    ⟨fixedMeshSymmetry_injective k a b,
      Finite.surjective_of_injective (fixedMeshSymmetry_injective k a b)⟩,
    fun {x y} => fixedMeshSymmetry_preserves k a b x y⟩

private def owner : Fin 3 → Fin 32 → Fin 7 :=
  ![![0,2,3,0,2,1,3,4,4,5,1,1,5,1,1,6,6,5,5,1,0,0,3,6,6,0,3,6,0,3,3,2],
    ![2,0,3,1,3,3,1,2,3,1,1,4,5,1,1,4,5,5,1,4,5,6,6,0,5,6,0,0,2,6,6,0],
    ![0,2,3,4,0,3,1,4,0,3,1,5,3,1,5,0,5,3,1,5,6,1,5,5,6,1,1,2,6,2,2,0]]

private def root : Fin 3 → Fin 7 → Fin 32 :=
  ![![0,5,1,2,7,9,15], ![1,3,0,2,11,12,21], ![0,6,1,2,3,11,20]]

private def rank : Fin 3 → Fin 32 → ℕ :=
  ![![0,0,0,1,1,0,1,0,1,0,1,2,1,2,2,0,1,2,3,3,3,3,3,2,3,2,2,3,1,1,1,1],
    ![0,0,0,0,2,1,1,1,3,3,2,0,0,3,3,1,1,1,4,2,2,0,1,3,3,1,3,2,1,2,3,1],
    ![0,0,0,0,1,1,0,1,2,2,1,0,3,2,1,3,3,4,3,2,0,4,3,3,1,5,5,2,2,2,1,1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def certificate (i : Fin 3) : MinorCertificate kleinMissing fixedMeshGraph where
  owner := owner i
  root := root i
  rank := rank i
  root_owned := (show ∀ (i : Fin 3) (k : Fin 7), owner i (root i k) = k by decide) i
  step := (show ∀ (i : Fin 3) (v : Fin 32), v ≠ root i (owner i v) →
    ∃ u, owner i u = owner i v ∧ rank i u < rank i v ∧ fixedMeshGraph.Adj u v by decide) i
  contact := (show ∀ (i : Fin 3) (a b : Fin 7), kleinMissing.Adj a b →
    ∃ x y, owner i x = a ∧ owner i y = b ∧ fixedMeshGraph.Adj x y by decide) i

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem jump_cover : ∀ x y : Fin 32, x ≠ y → ¬ fixedMeshGraph.Adj x y →
    ∃ (i : Fin 3) (k : Fin 8) (a b : Bool),
      let u := owner i (fixedMeshSymmetry k a b x)
      let v := owner i (fixedMeshSymmetry k a b y)
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by decide

/-- Every jump between nonadjacent vertices of the first Klein mesh
completes one of the three certified models of \(K_7-e\). -/
theorem fixed_mesh_jump_hasK7Minor (u v : Fin 4 × Fin 8)
    (hne : u ≠ v) (hn : ¬ (kleinMesh 4).Adj u v) :
    HasK7Minor (HegdeThomas.addEdge (kleinMesh 4) u v) := by
  obtain ⟨x,rfl⟩ := fixedMeshNumbering.surjective u
  obtain ⟨y,rfl⟩ := fixedMeshNumbering.surjective v
  obtain ⟨i,k,a,b,h⟩ := jump_cover x y (fun h => hne (congrArg fixedMeshNumbering h)) hn
  let e := (fixedMeshAutomorphism k a b).toEquiv
  let hom : fixedMeshGraph →g HegdeThomas.addEdge (kleinMesh 4) (fixedMeshNumbering x) (fixedMeshNumbering y) :=
    ⟨fixedMeshNumbering ∘ e.symm, fun {w z} hw => Or.inl <| by
      change fixedMeshGraph.Adj (e.symm w) (e.symm z)
      apply (fixedMeshSymmetry_preserves k a b (e.symm w) (e.symm z)).mp
      change fixedMeshGraph.Adj (e (e.symm w)) (e (e.symm z))
      simpa only [Equiv.apply_symm_apply] using hw⟩
  let M := (certificate i).model.comp (MinorModel.ofHom hom (fixedMeshNumbering.injective.comp e.symm.injective))
  have mem (w : Fin 32) (j : Fin 7) (h : owner i (fixedMeshSymmetry k a b w) = j) :
      fixedMeshNumbering w ∈ M.bag j := by
    refine ⟨e w,h,?_⟩
    change fixedMeshNumbering w = fixedMeshNumbering (e.symm (e w))
    rw [Equiv.symm_apply_apply]
  have jump : (HegdeThomas.addEdge (kleinMesh 4) (fixedMeshNumbering x) (fixedMeshNumbering y)).Adj
      (fixedMeshNumbering x) (fixedMeshNumbering y) := Or.inr ⟨hne, Or.inl ⟨rfl,rfl⟩⟩
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact k7_of_klein_jump M _ _ (mem x 0 hx) (mem y 1 hy) jump
  · exact k7_of_klein_jump M _ _ (mem y 0 hy) (mem x 1 hx) jump.symm

end Paper2.Surfaces.KleinSquareMesh
