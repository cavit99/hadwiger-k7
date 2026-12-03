module

public import Paper2.HighTangle.FanRimAlignment

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface Topology

/-- Crossing on a labelled rim is invariant under the open chart used to
read its plane drawing. -/
theorem pairsCrossOn_image_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {C : Set X} {a c b d : X} :
    PairsCrossOn (f '' C) (f a) (f c) (f b) (f d) ↔ PairsCrossOn C a c b d := by
  have hdiff : (f '' C) \ {f a, f c} = f '' (C \ {a, c}) := by
    rw [← image_pair, ← image_sdiff hf.injective]
  have hcomp (hb : b ∈ C) (hd : d ∈ C) (hab : a ≠ b) (hcb : c ≠ b) (had : a ≠ d) (hcd : c ≠ d) :
      connectedComponentIn ((f '' C) \ {f a, f c}) (f b) ≠
        connectedComponentIn ((f '' C) \ {f a, f c}) (f d) ↔
      connectedComponentIn (C \ {a, c}) b ≠ connectedComponentIn (C \ {a, c}) d := by
    have hb' : b ∈ C \ {a, c} := ⟨hb, fun h => h.elim hab.symm hcb.symm⟩
    have hd' : d ∈ C \ {a, c} := ⟨hd, fun h => h.elim had.symm hcd.symm⟩
    rw [hdiff, ← isEmbedding_image_connectedComponentIn hf hb',
      ← isEmbedding_image_connectedComponentIn hf hd',
      ne_eq, image_eq_image hf.injective]
  constructor
  · rintro ⟨ha, hb, hc, hd, hac, hbd, hab, had, hcb, hcd, h⟩
    have hbb := hf.injective.mem_set_image.1 hb
    have hdd := hf.injective.mem_set_image.1 hd
    have hab' := fun e => hab (congrArg f e)
    have had' := fun e => had (congrArg f e)
    have hcb' := fun e => hcb (congrArg f e)
    have hcd' := fun e => hcd (congrArg f e)
    exact ⟨hf.injective.mem_set_image.1 ha, hbb, hf.injective.mem_set_image.1 hc, hdd,
      fun e => hac (congrArg f e), fun e => hbd (congrArg f e), hab', had', hcb', hcd',
      (hcomp hbb hdd hab' hcb' had' hcd').1 h⟩
  · rintro ⟨ha, hb, hc, hd, hac, hbd, hab, had, hcb, hcd, h⟩
    exact ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, mem_image_of_mem _ hc, mem_image_of_mem _ hd,
      hf.injective.ne hac, hf.injective.ne hbd, hf.injective.ne hab, hf.injective.ne had,
      hf.injective.ne hcb, hf.injective.ne hcd, (hcomp hb hd hab hcb had hcd).2 h⟩

variable {V : Type} {G : SimpleGraph V}

/-- Read the nonalternation of the disjoint through-paths in the chart
whose missing point is on the centre side of the working rim. -/
theorem fan_feet_are_nonalternating_on_exterior {ι : Type} {x : V}
    (φ : PlaneEmbedding G univ) (C : G.Walk x x) (hc : C.IsCycle)
    (p : Fin 2 × ι → ℕ) (hp : ∀ a, p a < C.length)
    (P : ∀ i, G.Walk (C.getVert (p (0, i))) (C.getVert (p (1, i))))
    (hP : ∀ i, (P i).IsPath)
    (hPoutside : ∀ i, φ.pathImage (P i).support ⊆ (inner (φ.cycleImage C.support.dropLast))ᶜ)
    (hPdis : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) :
    ∀ i j, ¬ (p (0, i) < p (0, j) ∧ p (0, j) < p (1, i) ∧ p (1, i) < p (1, j)) := by
  let L := C.support.dropLast
  have hL := cycle_list_of_walk C hc
  have hlen : L.length = C.length := by simp [L]
  have hPI (a : Fin 2 × ι) : p a < L.length := hlen.symm ▸ hp a
  intro i j
  rintro ⟨ha, hb, hd⟩
  have hne : i ≠ j := fun e => ha.ne (congrArg (fun i => p (0, i)) e)
  have sep (i j : ℕ) (hi : i < C.length) (hj : j < C.length) (hne : i ≠ j) :
      C.getVert i ≠ C.getVert j := fun e => hne (cycle_vertex_inj hc hi hj e)
  have plen {a b : V} (Q : G.Walk a b) (hne : a ≠ b) : 2 ≤ Q.support.length := by
    cases Q with
    | nil => exact (hne rfl).elim
    | cons e R => exact Nat.succ_le_succ (List.length_pos_of_mem R.start_mem_support)
  let paths (i : ι) := PlaneEmbedding.isPathList_support (hP i) (fun _ _ => mem_univ _)
  have hi := plen (P i) (sep _ _ (hp _) (hp _) (ha.trans hb).ne)
  have hj := plen (P j) (sep _ _ (hp _) (hp _) (hb.trans hd).ne)
  obtain ⟨hK, hConn⟩ := φ.isCompact_isConnected_pathImage (paths i) hi
  have hConn' := (φ.isCompact_isConnected_pathImage (paths j) hj).2
  have hcross := φ.pairsCrossOn_cycleImage hL (fun _ _ => mem_univ _) ha hb hd (hPI (1, j))
  simp only [cycle_list_get] at hcross
  have hmeet := exterior_disc_crossing (φ.isOArc_cycleImage hL (fun _ _ => mem_univ _))
    (hPoutside i) (hPoutside j) hK hConn.isPreconnected hConn'.isPreconnected
    (φ.pt_mem_pathImage (paths i) hi (P i).start_mem_support) (φ.pt_mem_pathImage (paths i) hi (P i).end_mem_support)
    (φ.pt_mem_pathImage (paths j) hj (P j).start_mem_support) (φ.pt_mem_pathImage (paths j) hj (P j).end_mem_support) hcross
  exact Set.not_disjoint_iff_nonempty_inter.2 hmeet (φ.disjoint_pathImage (paths i) (paths j)
    (fun _ h h' => Set.disjoint_left.1 (hPdis hne) h h'))

end Paper2.HighTangle
