module

public import Paper2.HandoffStationary
public import Paper2.HandoffTunnel
public import Paper2.Returns

/-! The terminal minor construction in a rural strip. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph

namespace RuralStrip

variable {V : Type} {G : SimpleGraph V}

private theorem cycle_of_rotated_append {u v : V} {p : G.Walk u v} {q : G.Walk v u}
    (h : (p.append q).IsCycle) : (q.append p).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_append, Walk.tail_support_append] at h ⊢
  exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩,
    fun hn => h.2.1 (Walk.eq_nil_iff_nil.mpr (Walk.nil_append_iff.mpr
      ((Walk.nil_append_iff.mp (Walk.eq_nil_iff_nil.mp hn)).symm))),
    List.perm_append_comm.nodup_iff.mp h.2.2⟩

private theorem dropLast_vertices_subset {u v : V} (p : G.Walk u v) :
    walkVertices p.dropLast ⊆ walkVertices p := by
  intro z hz
  change z ∈ (p.take (p.length - 1)).support at hz
  rw [Walk.support_take] at hz
  exact List.mem_of_mem_take hz

private theorem mem_dropLast_or_end {u v z : V} (p : G.Walk u v)
    (hn : ¬ p.Nil) (hz : z ∈ walkVertices p) :
    z ∈ walkVertices p.dropLast ∨ z = v := by
  change z ∈ p.support at hz
  rw [← Walk.support_dropLast_concat hn, List.mem_append, List.mem_singleton] at hz
  exact hz

theorem dropLast_support_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).support.dropLast = p.support.dropLast ++ q.support.dropLast := by
  rw [Walk.support_append_eq_support_dropLast_append, List.dropLast_append_of_ne_nil q.support_ne_nil]

theorem mem_support_dropLast {u v z : V} {p : G.Walk u v} (hn : ¬ p.Nil)
    (hz : z ∈ walkVertices p.dropLast) : z ∈ p.support.dropLast := by
  change z ∈ p.dropLast.support at hz
  rwa [Walk.support_dropLast hn] at hz

theorem edge_to_start {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (hp : ¬ p.Nil) :
    ∃ a ∈ walkVertices p.dropLast, ∃ b ∈ walkVertices q.dropLast, G.Adj a b :=
  ⟨p.penultimate, p.dropLast.end_mem_support, v, q.dropLast.start_mem_support, p.adj_penultimate hp⟩

/-- The three consecutive arcs of a cycle give a rooted triangle model.
Each shared end belongs to the next arc. -/
def cycleTriangle {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w u)
    (hp : u ≠ v) (hq : v ≠ w) (hr : w ≠ u)
    (hCycle : ((p.append q).append r).IsCycle) : MinorModel (clique 3) G := by
  have h := hCycle.nodup_dropLast_support
  rw [dropLast_support_append, dropLast_support_append, List.nodup_append',
    List.nodup_append'] at h
  have hpN : ¬ p.Nil := fun hn => hp hn.eq
  have hqN : ¬ q.Nil := fun hn => hq hn.eq
  have hrN : ¬ r.Nil := fun hn => hr hn.eq
  have hPQ : Disjoint (walkVertices p.dropLast) (walkVertices q.dropLast) := by
    refine Set.disjoint_left.mpr (fun z hz ht => h.1.2.2 (mem_support_dropLast hpN hz)
      (mem_support_dropLast hqN ht))
  have hPR : Disjoint (walkVertices p.dropLast) (walkVertices r.dropLast) := by
    refine Set.disjoint_left.mpr (fun z hz ht => h.2.2
      (List.mem_append_left _ (mem_support_dropLast hpN hz)) (mem_support_dropLast hrN ht))
  have hQR : Disjoint (walkVertices q.dropLast) (walkVertices r.dropLast) := by
    refine Set.disjoint_left.mpr (fun z hz ht => h.2.2
      (List.mem_append_right _ (mem_support_dropLast hqN hz)) (mem_support_dropLast hrN ht))
  let B : Fin 3 → Set V := ![walkVertices p.dropLast, walkVertices q.dropLast, walkVertices r.dropLast]
  have right_01 : ∃ a ∈ B 0, ∃ b ∈ B 1, G.Adj a b :=
    edge_to_start p q (fun hn => hp hn.eq)
  have right_12 : ∃ a ∈ B 1, ∃ b ∈ B 2, G.Adj a b :=
    edge_to_start q r (fun hn => hq hn.eq)
  have right_20 : ∃ a ∈ B 2, ∃ b ∈ B 0, G.Adj a b :=
    edge_to_start r p (fun hn => hr hn.eq)
  have reverse {i j : Fin 3} (h : ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b) :
      ∃ a ∈ B j, ∃ b ∈ B i, G.Adj a b := by
    obtain ⟨a, ha, b, hb, hab⟩ := h
    exact ⟨b, hb, a, ha, hab.symm⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact p.dropLast.connected_induce_support
    · exact q.dropLast.connected_induce_support
    · exact r.dropLast.connected_induce_support
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | exact hPQ | exact hPR | exact hQR |
        exact hPQ.symm | exact hPR.symm | exact hQR.symm
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | exact right_01 | exact right_12 | exact right_20 |
        exact reverse right_01 | exact reverse right_12 | exact reverse right_20

/-- Four pieces of the marked outer cycle and the two flanks of the
short detour into the inner cycle. The three retained marks are visited in
the order given by the four outer remainder pieces. -/
structure Sector (G : SimpleGraph V) where
  apex : Fin 3 ↪ V
  mark : Fin 3 ↪ V
  xLeft : V
  xRight : V
  yLeft : V
  yRight : V
  x_ne : xLeft ≠ xRight
  y_ne : yLeft ≠ yRight
  outerGap : G.Walk xLeft xRight
  outerLead : G.Walk xRight (mark 0)
  outer₀₁ : G.Walk (mark 0) (mark 1)
  outer₁₂ : G.Walk (mark 1) (mark 2)
  outerTail : G.Walk (mark 2) xLeft
  innerGap : G.Walk yLeft yRight
  innerRest : G.Walk yRight yLeft
  flankLeft : G.Walk xLeft yLeft
  flankRight : G.Walk xRight yRight
  outer_isCycle : (outerGap.append
    (((outerLead.append outer₀₁).append outer₁₂).append outerTail)).IsCycle
  inner_isCycle : (innerGap.append innerRest).IsCycle
  inner_rest_length : 2 ≤ innerRest.length
  flankLeft_isPath : flankLeft.IsPath
  flankRight_isPath : flankRight.IsPath
  rings_disjoint : Disjoint
    (walkVertices (outerGap.append (((outerLead.append outer₀₁).append outer₁₂).append outerTail)))
    (walkVertices (innerGap.append innerRest))
  flanks_disjoint : Disjoint (walkVertices flankLeft) (walkVertices flankRight)
  left_outer : ∀ x ∈ walkVertices flankLeft, x ∈
    walkVertices (outerGap.append (((outerLead.append outer₀₁).append outer₁₂).append outerTail)) →
      x = xLeft
  right_outer : ∀ x ∈ walkVertices flankRight, x ∈
    walkVertices (outerGap.append (((outerLead.append outer₀₁).append outer₁₂).append outerTail)) →
      x = xRight
  left_inner : ∀ x ∈ walkVertices flankLeft, x ∈ walkVertices (innerGap.append innerRest) → x = yLeft
  right_inner : ∀ x ∈ walkVertices flankRight, x ∈ walkVertices (innerGap.append innerRest) → x = yRight

variable (S : Sector G)

def Sector.outerRest : G.Walk S.xRight S.xLeft :=
  (((S.outerLead.append S.outer₀₁).append S.outer₁₂).append S.outerTail)

def Sector.outer : G.Walk S.xLeft S.xLeft := S.outerGap.append S.outerRest

def Sector.inner : G.Walk S.yLeft S.yLeft := S.innerGap.append S.innerRest

def Sector.detour : G.Walk S.xLeft S.xRight :=
  (S.flankLeft.append S.innerGap).append S.flankRight.reverse

def Sector.finalArc : G.Walk (S.mark 2) (S.mark 0) :=
  (S.outerTail.append S.detour).append S.outerLead

def Sector.rewired : G.Walk (S.mark 0) (S.mark 0) :=
  (S.outer₀₁.append S.outer₁₂).append S.finalArc

def Sector.remainder : Set V := walkVertices S.innerRest.tail.dropLast

private theorem append_vertices {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkVertices (p.append q) = walkVertices p ∪ walkVertices q := by
  ext x
  exact Walk.mem_support_append_iff p q

private theorem reverse_vertices {u v : V} (p : G.Walk u v) :
    walkVertices p.reverse = walkVertices p := by
  simp [walkVertices, Walk.support_reverse]

private theorem Sector.outerRest_le : walkVertices S.outerRest ⊆ walkVertices S.outer := by
  rw [Sector.outer, append_vertices]
  exact subset_union_right

private theorem Sector.outerGap_le : walkVertices S.outerGap ⊆ walkVertices S.outer := by
  rw [Sector.outer, append_vertices]
  exact subset_union_left

private theorem Sector.innerGap_le : walkVertices S.innerGap ⊆ walkVertices S.inner := by
  rw [Sector.inner, append_vertices]
  exact subset_union_left

private theorem Sector.innerRest_le : walkVertices S.innerRest ⊆ walkVertices S.inner := by
  rw [Sector.inner, append_vertices]
  exact subset_union_right

private theorem Sector.outerRest_path : S.outerRest.IsPath :=
  S.outer_isCycle.isPath_of_append_right (fun hn => S.x_ne hn.eq)

private theorem Sector.detour_path : S.detour.IsPath := by
  have hg : S.innerGap.IsPath :=
    S.inner_isCycle.isPath_of_append_left (fun hn => S.y_ne hn.eq.symm)
  apply Handoff.archRail_isPath S.flankLeft_isPath hg S.flankRight_isPath.reverse
  · intro x hx hy
    exact S.left_inner x hx (S.innerGap_le hy)
  · intro x hx hy
    exact S.right_inner x (reverse_vertices S.flankRight ▸ hy) (S.innerGap_le hx)
  · intro x hx hy
    exact Set.disjoint_left.mp S.flanks_disjoint hx (reverse_vertices S.flankRight ▸ hy)

private theorem Sector.detour_outer_contact {x : V}
    (hd : x ∈ walkVertices S.detour) (ho : x ∈ walkVertices S.outer) :
    x = S.xLeft ∨ x = S.xRight := by
  rw [Sector.detour, append_vertices, append_vertices, reverse_vertices] at hd
  rcases hd with (hl | hg) | hr
  · exact Or.inl (S.left_outer x hl ho)
  · exact (Set.disjoint_left.mp S.rings_disjoint ho (S.innerGap_le hg)).elim
  · exact Or.inr (S.right_outer x hr ho)

private theorem path_tail_start_avoided {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at h
  exact h.1

theorem Sector.rewired_isCycle : S.rewired.IsCycle := by
  have hlong : 1 < S.detour.length := by
    have hx : S.xLeft ≠ S.yLeft := by
      intro he
      exact Set.disjoint_left.mp S.rings_disjoint S.outer.start_mem_support
        (he.symm ▸ S.inner.start_mem_support)
    have hleft := Walk.not_nil_iff_lt_length.mp (show ¬ S.flankLeft.Nil from fun h => hx h.eq)
    have hinner := Walk.not_nil_iff_lt_length.mp
      (show ¬ S.innerGap.Nil from fun h => S.y_ne h.eq)
    change 0 < S.flankLeft.length at hleft
    simp only [Sector.detour, Walk.length_append, Walk.length_reverse]
    omega
  have hcycle := S.outerRest_path.isCycle_append S.detour_path (by
    intro v hv hr
    have hs := S.detour_outer_contact (List.mem_of_mem_tail hr)
      (S.outerRest_le (List.mem_of_mem_tail hv))
    rcases hs with rfl | rfl
    · exact path_tail_start_avoided S.detour_path hr
    · exact path_tail_start_avoided S.outerRest_path hv) (Or.inr hlong)
  have hp : (S.outerLead.append
      (((S.outer₀₁.append S.outer₁₂).append S.outerTail).append S.detour)).IsCycle := by
    simpa only [Sector.outerRest, Walk.append_assoc] using hcycle
  simpa only [Sector.rewired, Sector.finalArc, Walk.append_assoc] using cycle_of_rotated_append hp

private theorem Sector.rewired_vertices :
    walkVertices S.rewired ⊆ walkVertices S.outer ∪ walkVertices S.detour := by
  rw [Sector.rewired, Sector.finalArc, append_vertices, append_vertices, append_vertices, append_vertices]
  have hs := S.outerRest_le
  rw [Sector.outerRest, append_vertices, append_vertices, append_vertices] at hs
  rintro x ((h₀ | h₁) | (h₂ | hd) | h₃)
  · exact Or.inl (hs (Or.inl (Or.inl (Or.inr h₀))))
  · exact Or.inl (hs (Or.inl (Or.inr h₁)))
  · exact Or.inl (hs (Or.inr h₂))
  · exact Or.inr hd
  · exact Or.inl (hs (Or.inl (Or.inl (Or.inl h₃))))


private theorem cycle_arcs_meet_at_ends {u v z : V} {p : G.Walk u v} {q : G.Walk v u}
    (huv : u ≠ v) (hc : (p.append q).IsCycle)
    (hp : z ∈ walkVertices p) (hq : z ∈ walkVertices q) : z = u ∨ z = v := by
  have h := hc.nodup_dropLast_support
  rw [dropLast_support_append, List.nodup_append'] at h
  rcases mem_dropLast_or_end p (fun hn => huv hn.eq) hp with hp' | hp'
  · rcases mem_dropLast_or_end q (fun hn => huv hn.eq.symm) hq with hq' | hq'
    · exact (h.2.2 (mem_support_dropLast (show ¬ p.Nil from fun hn => huv hn.eq) hp')
        (mem_support_dropLast (show ¬ q.Nil from fun hn => huv hn.eq.symm) hq')).elim
    · exact Or.inl hq'
  · exact Or.inr hp'

private theorem path_end_avoided {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hn : ¬ p.Nil) : v ∉ walkVertices p.dropLast := by
  have h := hp.support_nodup
  rw [← Walk.support_dropLast_concat hn, List.nodup_append'] at h
  intro hv
  exact h.2.2 hv (List.mem_singleton.mpr rfl)

private theorem tail_support_subset {u v : V} (p : G.Walk u v) (hn : ¬ p.Nil) :
    walkVertices p.tail ⊆ walkVertices p := by
  intro x hx
  change x ∈ p.tail.support at hx
  rw [p.support_tail_of_not_nil hn] at hx
  exact List.mem_of_mem_tail hx

theorem Sector.remainder_connected : (G.induce S.remainder).Connected :=
  S.innerRest.tail.dropLast.connected_induce_support

private theorem Sector.innerRest_nonnil : ¬ S.innerRest.Nil :=
  fun hn => S.y_ne hn.eq.symm

private theorem Sector.innerRest_path : S.innerRest.IsPath :=
  S.inner_isCycle.isPath_of_append_right (fun hn => S.y_ne hn.eq)

private theorem Sector.remainder_le_rest : S.remainder ⊆ walkVertices S.innerRest :=
  (dropLast_vertices_subset S.innerRest.tail).trans (tail_support_subset _ S.innerRest_nonnil)

private theorem Sector.remainder_le : S.remainder ⊆ walkVertices S.inner :=
  S.remainder_le_rest.trans S.innerRest_le

private theorem Sector.remainder_avoids_right : S.yRight ∉ S.remainder := by
  intro h
  have hs := dropLast_vertices_subset S.innerRest.tail h
  change S.yRight ∈ S.innerRest.tail.support at hs
  rw [S.innerRest.support_tail_of_not_nil S.innerRest_nonnil] at hs
  exact path_tail_start_avoided S.innerRest_path hs

private theorem Sector.remainder_avoids_left : S.yLeft ∉ S.remainder := by
  apply path_end_avoided S.innerRest_path.tail
  rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
  have := S.inner_rest_length
  omega

theorem Sector.remainder_avoids_detour : Disjoint S.remainder (walkVertices S.detour) := by
  apply Set.disjoint_left.mpr
  intro x hx hd
  rw [Sector.detour, append_vertices, append_vertices, reverse_vertices] at hd
  rcases hd with (h | h) | h
  · exact S.remainder_avoids_left ((S.left_inner x h (S.remainder_le hx)) ▸ hx)
  · rcases cycle_arcs_meet_at_ends S.y_ne S.inner_isCycle h (S.remainder_le_rest hx) with rfl | rfl
    · exact S.remainder_avoids_left hx
    · exact S.remainder_avoids_right hx
  · exact S.remainder_avoids_right ((S.right_inner x h (S.remainder_le hx)) ▸ hx)

/-- The three rooted triangle bags lie on the rewired cycle. -/
def Sector.triangle : MinorModel (clique 3) G :=
  cycleTriangle S.outer₀₁ S.outer₁₂ S.finalArc
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (S.mark.injective h))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (S.mark.injective h))
    (fun h => (by decide : (2 : Fin 3) ≠ 0) (S.mark.injective h))
    S.rewired_isCycle

theorem Sector.mark_mem_triangle (i : Fin 3) : S.mark i ∈ S.triangle.bag i := by
  fin_cases i
  · exact S.outer₀₁.dropLast.start_mem_support
  · exact S.outer₁₂.dropLast.start_mem_support
  · exact S.finalArc.dropLast.start_mem_support

theorem Sector.triangle_on_rewired (i : Fin 3) :
    S.triangle.bag i ⊆ walkVertices S.rewired := by
  rw [Sector.rewired, append_vertices, append_vertices]
  fin_cases i
  · exact (dropLast_vertices_subset S.outer₀₁).trans (subset_union_left.trans subset_union_left)
  · exact (dropLast_vertices_subset S.outer₁₂).trans (subset_union_right.trans subset_union_left)
  · exact (dropLast_vertices_subset S.finalArc).trans subset_union_right

private theorem Sector.rewired_in_rest_or_detour :
    walkVertices S.rewired ⊆ walkVertices S.outerRest ∪ walkVertices S.detour := by
  simp only [Sector.rewired, Sector.finalArc, append_vertices, Sector.outerRest]
  rintro x ((h₀ | h₁) | (h₂ | hd) | h₃)
  · exact Or.inl (Or.inl (Or.inl (Or.inr h₀)))
  · exact Or.inl (Or.inl (Or.inr h₁))
  · exact Or.inl (Or.inr h₂)
  · exact Or.inr hd
  · exact Or.inl (Or.inl (Or.inl (Or.inl h₃)))

theorem Sector.gap_interior_avoids_rewired {x : V}
    (hx : x ∈ walkVertices S.outerGap) (hl : x ≠ S.xLeft) (hr : x ≠ S.xRight) :
    x ∉ walkVertices S.rewired := by
  intro he
  rcases S.rewired_in_rest_or_detour he with h | h
  · exact (cycle_arcs_meet_at_ends S.x_ne S.outer_isCycle hx h).elim hl hr
  · exact (S.detour_outer_contact h (S.outerGap_le hx)).elim hl hr

/-- The marks and spokes reserved strictly within one sector. -/
structure Marks (S : Sector G) where
  reserve : StationaryPair 3 ↪ V
  reserve_on_gap : ∀ p, reserve p ∈ walkVertices S.outerGap ∧
    reserve p ≠ S.xLeft ∧ reserve p ≠ S.xRight
  reserve_sees : ∀ p i, G.Adj (S.apex i) (reserve p)
  mark_sees : ∀ i j, G.Adj (S.apex i) (S.mark j)
  spokeFoot : Fin 3 → V
  spoke : ∀ i, G.Walk (S.mark i) (spokeFoot i)
  spoke_path : ∀ i, (spoke i).IsPath
  spoke_foot : ∀ i, spokeFoot i ∈ S.remainder
  spoke_outer : ∀ i x, x ∈ walkVertices (spoke i) → x ∈ walkVertices S.outer → x = S.mark i
  spoke_detour : ∀ i, Disjoint (walkVertices (spoke i)) (walkVertices S.detour)
  outer_avoids_apex : Disjoint (walkVertices S.outer) (Set.range S.apex)
  inner_avoids_apex : Disjoint (walkVertices S.inner) (Set.range S.apex)
  flanks_avoid_apex : Disjoint (walkVertices S.flankLeft ∪ walkVertices S.flankRight) (Set.range S.apex)
  spokes_avoid_apex : ∀ i, Disjoint (walkVertices (spoke i)) (Set.range S.apex)

/-- The marks and spokes together with the three rerouted anchor paths. -/
structure Links (S : Sector G) extends Marks S where
  anchorStart : Fin 3 → V
  anchorFoot : Fin 3 → V
  anchor : ∀ i, G.Walk (anchorStart i) (anchorFoot i)
  anchor_sees : ∀ i, G.Adj (S.apex i) (anchorStart i)
  anchor_foot : ∀ i, anchorFoot i ∈ S.remainder
  anchor_away : ∀ i, Disjoint (walkVertices (anchor i))
    (walkVertices S.outer ∪ walkVertices S.detour)
  anchors_avoid_apex : ∀ i, Disjoint (walkVertices (anchor i)) (Set.range S.apex)

variable {S}

def Links.fourth (L : Links S) : Set V :=
  (S.remainder ∪ ⋃ i, walkVertices (L.spoke i).tail) ∪ ⋃ i, walkVertices (L.anchor i)

private theorem connected_with_patches {A : Set V} {ι : Type} (P : ι → Set V)
    (ha : (G.induce A).Connected) (hp : ∀ i, (G.induce (P i)).Connected)
    (hMeet : ∀ i, (A ∩ P i).Nonempty) : (G.induce (A ∪ ⋃ i, P i)).Connected := by
  obtain ⟨a⟩ := ha.nonempty
  apply SimpleGraph.induce_connected_of_patches a.val (Or.inl a.property)
  rintro x (hx | hx)
  · exact ⟨A, subset_union_left, a.property, hx, ha a ⟨x, hx⟩⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hiConn := SimpleGraph.induce_union_connected ha.preconnected (hp i).preconnected (hMeet i)
    have hiSub : A ∪ P i ⊆ A ∪ ⋃ i, P i := union_subset subset_union_left
      ((Set.subset_iUnion P i).trans subset_union_right)
    exact ⟨A ∪ P i, hiSub, Or.inl a.property, Or.inr hi, hiConn _ _⟩

private theorem Links.spoke_nonnil (L : Links S) (i : Fin 3) : ¬ (L.spoke i).Nil := by
  intro he
  have hm : S.mark i ∈ walkVertices S.outer := by
    apply S.outerRest_le
    fin_cases i
    · exact Walk.support_subset_support_append_left _ _
        (Walk.support_subset_support_append_left _ _
          (Walk.support_subset_support_append_right _ _ S.outer₀₁.start_mem_support))
    · exact Walk.support_subset_support_append_left _ _
        (Walk.support_subset_support_append_right _ _ S.outer₁₂.start_mem_support)
    · exact Walk.support_subset_support_append_right _ _ S.outerTail.start_mem_support
  exact Set.disjoint_left.mp S.rings_disjoint hm (he.eq.symm ▸ S.remainder_le (L.spoke_foot i))

theorem Links.fourth_connected (L : Links S) : (G.induce L.fourth).Connected := by
  apply connected_with_patches _
  · exact connected_with_patches _ S.remainder_connected
      (fun i => (L.spoke i).tail.connected_induce_support)
      (fun i => ⟨L.spokeFoot i, L.spoke_foot i, (L.spoke i).tail.end_mem_support⟩)
  · exact fun i => (L.anchor i).connected_induce_support
  · exact fun i => ⟨L.anchorFoot i, Or.inl (L.anchor_foot i), (L.anchor i).end_mem_support⟩

theorem Links.fourth_avoids_frame (L : Links S) :
    Disjoint L.fourth (walkVertices S.outer ∪ walkVertices S.detour) := by
  refine Set.disjoint_left.mpr (fun x hx he => ?_)
  rcases hx with (hx | hx) | hx
  · rcases he with ho | hd
    · exact Set.disjoint_left.mp S.rings_disjoint ho (S.remainder_le hx)
    · exact Set.disjoint_left.mp S.remainder_avoids_detour hx hd
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have hSub := tail_support_subset (L.spoke i) (L.spoke_nonnil i) hi
    rcases he with ho | hd
    · have hMark := L.spoke_outer i x hSub ho
      subst x
      change S.mark i ∈ (L.spoke i).tail.support at hi
      rw [(L.spoke i).support_tail_of_not_nil (L.spoke_nonnil i)] at hi
      exact path_tail_start_avoided (L.spoke_path i) hi
    · exact Set.disjoint_left.mp (L.spoke_detour i) hSub hd
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (L.anchor_away i) hi he

theorem Links.fourth_avoids_apex (L : Links S) : Disjoint L.fourth (Set.range S.apex) := by
  refine Set.disjoint_left.mpr (fun x hx he => ?_)
  rcases hx with (hx | hx) | hx
  · exact Set.disjoint_left.mp L.inner_avoids_apex (S.remainder_le hx) he
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (L.spokes_avoid_apex i)
      (tail_support_subset (L.spoke i) (L.spoke_nonnil i) hi) he
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (L.anchors_avoid_apex i) hi he

theorem Links.triangle_avoids_apex (L : Links S) (i : Fin 3) :
    Disjoint (S.triangle.bag i) (Set.range S.apex) := by
  refine Disjoint.mono_left ((S.triangle_on_rewired i).trans S.rewired_vertices) ?_
  have hD : Disjoint (walkVertices S.detour) (Set.range S.apex) := by
    rw [Sector.detour, append_vertices, append_vertices, reverse_vertices]
    apply Set.disjoint_left.mpr
    rintro x ((hx | hx) | hx) hA
    · exact Set.disjoint_left.mp L.flanks_avoid_apex (Or.inl hx) hA
    · exact Set.disjoint_left.mp L.inner_avoids_apex (S.innerGap_le hx) hA
    · exact Set.disjoint_left.mp L.flanks_avoid_apex (Or.inr hx) hA
  exact L.outer_avoids_apex.union_left hD

theorem Links.fourth_touches_triangle (L : Links S) (i : Fin 3) :
    ∃ x ∈ S.triangle.bag i, ∃ y ∈ L.fourth, G.Adj x y :=
  ⟨S.mark i, S.mark_mem_triangle i, (L.spoke i).snd,
    Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, (L.spoke i).tail.start_mem_support⟩)),
    (L.spoke i).adj_snd (L.spoke_nonnil i)⟩


/-- A selected rural sector produces the seven branch sets of the paper.
The marked outer arcs and the trimmed inner return form four moving bags.
Three actual vertices on the freed outer arc complete the apex clique. -/
theorem Links.hasK7Minor (L : Links S) : HasK7Minor G := by
  have hFourth (i : Fin 3) : Disjoint (S.triangle.bag i) L.fourth :=
    (L.fourth_avoids_frame.mono_right
      ((S.triangle_on_rewired i).trans S.rewired_vertices)).symm
  let bags : MinorModel (⊤ : SimpleGraph (Fin 3 ⊕ Fin 1)) G := {
    bag := Sum.elim S.triangle.bag (fun _ => L.fourth)
    connected := by
      intro i
      rcases i with i | _
      · exact S.triangle.connected i
      · exact L.fourth_connected
    disjoint := by
      intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · exact S.triangle.disjoint (fun he => hij (congrArg Sum.inl he))
      · exact hFourth i
      · exact (hFourth j).symm
      · exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim
    contact := by
      intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · exact S.triangle.contact (fun he => hij.ne (congrArg Sum.inl he))
      · exact L.fourth_touches_triangle i
      · obtain ⟨x, hx, y, hy, hadj⟩ := L.fourth_touches_triangle j
        exact ⟨y, hy, x, hx, hadj.symm⟩
      · exact (hij.ne (congrArg Sum.inr (Subsingleton.elim i j))).elim }
  let e : Fin 4 ≃ Fin 3 ⊕ Fin 1 := (finSumFinEquiv (m := 3) (n := 1)).symm
  let core : MinorModel (clique 4) G := {
    bag := bags.bag ∘ e
    connected := fun i => bags.connected (e i)
    disjoint := fun i j h => bags.disjoint (fun he => h (e.injective he))
    contact := by
      intro i j hij
      exact bags.contact (fun he => hij.ne (e.injective he)) }
  let completion : StationaryCompletion G 3 core := {
    root := S.apex
    support := fun p => {L.reserve p}
    connected := by
      intro p
      have h := (Walk.nil : G.Walk (L.reserve p) (L.reserve p)).connected_induce_support
      simp
    disjoint := by
      intro p q hne
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      apply hne
      exact L.reserve.injective ((Set.mem_singleton_iff.mp hx).symm.trans
        (Set.mem_singleton_iff.mp hy))
    avoids_roots := by
      intro p i hi
      exact Set.disjoint_left.mp L.outer_avoids_apex
        (S.outerGap_le (L.reserve_on_gap p).1) ⟨i, Set.mem_singleton_iff.mp hi⟩
    avoids_core := by
      intro p i
      refine Set.disjoint_left.mpr (fun x hx hxI => ?_)
      obtain rfl := Set.mem_singleton_iff.mp hx
      change L.reserve p ∈ bags.bag (e i) at hxI
      obtain ⟨hGap, hl, hr⟩ := L.reserve_on_gap p
      rcases h : e i with j | j
      · rw [h] at hxI
        exact S.gap_interior_avoids_rewired hGap hl hr (S.triangle_on_rewired j hxI)
      · rw [h] at hxI
        exact Set.disjoint_left.mp L.fourth_avoids_frame hxI (Or.inl (S.outerGap_le hGap))
    root_avoids_core := by
      intro i j hx
      change S.apex i ∈ bags.bag (e j) at hx
      rcases h : e j with k | k
      · rw [h] at hx
        exact Set.disjoint_left.mp (L.triangle_avoids_apex k) hx ⟨i, rfl⟩
      · rw [h] at hx
        exact Set.disjoint_left.mp L.fourth_avoids_apex hx ⟨i, rfl⟩
    left_contact := fun p => ⟨L.reserve p, rfl, L.reserve_sees p p.val.1⟩
    right_contact := fun p => ⟨L.reserve p, rfl, L.reserve_sees p p.val.2⟩
    sees_core := by
      intro i j
      change ∃ x ∈ bags.bag (e j), G.Adj (S.apex i) x
      rcases e j with k | k
      · exact ⟨S.mark k, S.mark_mem_triangle k, L.mark_sees i k⟩
      · exact ⟨L.anchorStart i,
          Or.inr (Set.mem_iUnion.mpr ⟨i, (L.anchor i).start_mem_support⟩), L.anchor_sees i⟩ }
  exact ⟨completion.model⟩


/-- The interior and inner rim of a sector may be entered from elsewhere
in the annulus only through its two side rungs. Here the forbidden vertices
are the outer cycle and the deleted apices. -/
structure SectorBoundary (G : SimpleGraph V) (forbidden inner : Set V) where
  interior : Set V
  outerEnd : Fin 2 → V
  innerEnd : Fin 2 → V
  side : ∀ i, G.Walk (outerEnd i) (innerEnd i)
  side_path : ∀ i, (side i).IsPath
  outer_end : ∀ i, outerEnd i ∈ forbidden
  inner_end : ∀ i, innerEnd i ∈ inner
  side_avoids_forbidden : ∀ i x, x ∈ walkVertices (side i) → x ∈ forbidden → x = outerEnd i
  side_avoids_interior : ∀ i, Disjoint (walkVertices (side i)) interior
  entry : ∀ ⦃x y⦄, G.Adj x y → x ∉ forbidden → x ∉ inner →
    y ∉ inner → x ∉ interior → y ∈ interior → ∃ i, x ∈ walkVertices (side i)

variable {F D : Set V}

private theorem SectorBoundary.follow_side (B : SectorBoundary G F D)
    (i : Fin 2) {x : V} (hx : x ∈ walkVertices (B.side i)) (hF : x ∉ F) :
    ∃ y ∈ D, ∃ p : G.Walk x y, Disjoint (walkVertices p) (F ∪ B.interior) := by
  classical
  let s := B.side i
  have hsupp : x ∈ s.support := hx
  let p := s.dropUntil x hsupp
  refine ⟨B.innerEnd i, B.inner_end i, p, Set.disjoint_left.mpr ?_⟩
  intro z hz hbad
  have hs := s.support_dropUntil_subset_support hsupp hz
  rcases hbad with h | h
  · have hz' := B.side_avoids_forbidden i z hs h
    subst z
    have hne : B.outerEnd i ≠ x := fun he => hF (he ▸ B.outer_end i)
    have hc : ((s.takeUntil x hsupp).append p).IsPath := by
      change ((s.takeUntil x hsupp).append (s.dropUntil x hsupp)).IsPath
      rw [Walk.take_spec]
      exact B.side_path i
    exact (Walk.IsPath.ne_of_mem_support_of_append hc hne (s.takeUntil x hsupp).start_mem_support hz) rfl
  · exact Set.disjoint_left.mp (B.side_avoids_interior i) hs h

/-- Follow the original walk to the inner cycle unless it meets a side
rung, where one can turn and follow that rung instead. -/
theorem SectorBoundary.reroute (B : SectorBoundary G F D)
    {u v : V} (p : G.Walk u v) (hStart : u ∉ B.interior)
    (hEnd : v ∈ D) (hEndOutside : v ∉ B.interior)
    (hFirst : ∀ z ∈ walkVertices p, z ∈ D → z = v) (hp : Disjoint (walkVertices p) F) :
    ∃ y ∈ D, ∃ q : G.Walk u y, Disjoint (walkVertices q) (F ∪ B.interior) := by
  induction p with
  | nil =>
      exact ⟨_, hEnd, Walk.nil, Set.disjoint_left.mpr (fun x hx hbad => by
        obtain rfl := List.mem_singleton.mp hx
        exact hbad.elim (Set.disjoint_left.mp hp (Walk.start_mem_support _)) hStart)⟩
  | @cons u x v e p ih =>
      have huF := Set.disjoint_left.mp hp (Walk.start_mem_support (p.cons e))
      by_cases huD : u ∈ D
      · exact ⟨u, huD, Walk.nil, Set.disjoint_left.mpr (fun a ha hbad => by
          obtain rfl := List.mem_singleton.mp ha
          exact hbad.elim huF hStart)⟩
      by_cases hSide : ∃ i, u ∈ walkVertices (B.side i)
      · obtain ⟨i, hi⟩ := hSide
        exact B.follow_side i hi huF
      have hxBad : x ∉ B.interior := by
        intro h
        by_cases hxD : x ∈ D
        · exact hEndOutside ((hFirst x (List.mem_cons_of_mem _ p.start_mem_support) hxD) ▸ h)
        · exact hSide (B.entry e huF huD hxD hStart h)
      have hSub : walkVertices p ⊆ walkVertices (p.cons e) :=
        fun _ h => List.mem_cons_of_mem _ h
      have hp' : Disjoint (walkVertices p) F := hp.mono_left hSub
      obtain ⟨y, hy, q, hq⟩ := ih hxBad hEnd hEndOutside (fun z hz => hFirst z (hSub hz)) hp'
      refine ⟨y, hy, q.cons e, Set.disjoint_left.mpr ?_⟩
      intro z hz hbad
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hbad.elim huF hStart
      · exact Set.disjoint_left.mp hq hz hbad

/-- Seven disjoint sectors leave one avoiding the starts and selected
inner endpoints of three anchor walks. The six-point bound allows either
kind of endpoint to lie in the annulus. -/
theorem exists_sector_avoiding_anchors [Finite V]
    (bad : Fin 7 → Set V) (hSep : Pairwise fun i j => Disjoint (bad i) (bad j))
    (start finish : Fin 3 → V) :
    ∃ i, Disjoint (bad i) (Set.range start ∪ Set.range finish) := by
  classical
  let endpoints := Set.range start ∪ Set.range finish
  have range_bound (f : Fin 3 → V) : (Set.range f).ncard ≤ 3 := by
    rw [← Set.image_univ]
    simpa using (Set.ncard_image_le (f := f) (s := (Set.univ : Set (Fin 3))))
  have hbound := (Set.ncard_union_le (Set.range start) (Set.range finish)).trans
    (Nat.add_le_add (range_bound start) (range_bound finish))
  by_contra h
  have hM (i : Fin 7) : ∃ x, x ∈ bad i ∧ x ∈ endpoints := by
    by_contra! h'
    exact h ⟨i, Set.disjoint_left.mpr h'⟩
  choose x hx using hM
  let inject (i : Fin 7) : endpoints := ⟨x i, (hx i).2⟩
  have hi : Function.Injective inject := by
    intro i j h'
    by_contra hij
    have he : x i = x j := congrArg Subtype.val h'
    exact Set.disjoint_left.mp (hSep hij) (hx i).1 (he.symm ▸ (hx j).1)
  have h' := Nat.card_le_card_of_injective inject hi
  rw [Nat.card_fin, Nat.card_coe_set_eq] at h'
  exact (not_lt_of_ge h' (Nat.lt_of_le_of_lt hbound (by decide))).elim

theorem exists_sector_and_rerouted_anchors [Finite V]
    (B : Fin 7 → SectorBoundary G F D)
    (hSep : Pairwise fun i j => Disjoint (B i).interior (B j).interior)
    {start finish : Fin 3 → V} (p : ∀ i, G.Walk (start i) (finish i))
    (hEnd : ∀ i, finish i ∈ D)
    (hFirst : ∀ i z, z ∈ walkVertices (p i) → z ∈ D → z = finish i)
    (hAvoid : ∀ i, Disjoint (walkVertices (p i)) F) :
    ∃ k : Fin 7, ∀ i : Fin 3, ∃ y ∈ D, ∃ q : G.Walk (start i) y,
      Disjoint (walkVertices q) (F ∪ (B k).interior) := by
  obtain ⟨k, hk⟩ := exists_sector_avoiding_anchors (fun i => (B i).interior) hSep start finish
  refine ⟨k, fun i => (B k).reroute (p i) ?_ (hEnd i) ?_ (hFirst i) (hAvoid i)⟩
  · intro h
    exact Set.disjoint_left.mp hk h (Or.inl ⟨i, rfl⟩)
  · intro h
    exact Set.disjoint_left.mp hk h (Or.inr ⟨i, rfl⟩)


/-- The trimmed return is exactly the portion of the inner circle left
after deleting the closed detour arc. -/
theorem Sector.remainder_eq_inner_diff_gap (S : Sector G) :
    S.remainder = walkVertices S.inner \ walkVertices S.innerGap := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨S.remainder_le hx, fun h =>
      (cycle_arcs_meet_at_ends S.y_ne S.inner_isCycle h (S.remainder_le_rest hx)).elim
        (fun he => S.remainder_avoids_left (he ▸ hx))
        (fun he => S.remainder_avoids_right (he ▸ hx))⟩
  · intro x hx
    have hxRest : x ∈ walkVertices S.innerRest := by
      have h := hx.1
      rw [Sector.inner, append_vertices] at h
      exact h.resolve_left hx.2
    have hneR : x ≠ S.yRight := fun he => hx.2 (he.symm ▸ S.innerGap.end_mem_support)
    have hneL : x ≠ S.yLeft := fun he => hx.2 (he.symm ▸ S.innerGap.start_mem_support)
    have ht : x ∈ walkVertices S.innerRest.tail := by
      change x ∈ S.innerRest.tail.support
      rw [S.innerRest.support_tail_of_not_nil S.innerRest_nonnil]
      change x ∈ S.innerRest.support at hxRest
      rw [← S.innerRest.cons_tail_support, List.mem_cons] at hxRest
      exact hxRest.resolve_left hneR
    have hRest : ¬ S.innerRest.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_tail]
      have := S.inner_rest_length
      omega
    exact (mem_dropLast_or_end S.innerRest.tail hRest ht).resolve_right hneL

/-- From seven explicit annular regions in the rural drawing, route the
three off-face neighbours and build the seven branch sets. The region
data specify where an edge can enter a sector and where its detour lies. -/
theorem hasK7Minor_of_annular_sectors [Finite V]
    (A : Fin 3 ↪ V) {C D : Set V} (S : Fin 7 → Sector G)
    (B : Fin 7 → SectorBoundary G (C ∪ Set.range A) D)
    (hA : ∀ i, (S i).apex = A)
    (hOuter : ∀ i, walkVertices (S i).outer = C)
    (hInner : ∀ i, walkVertices (S i).inner = D)
    (hDisjoint : Pairwise fun i j => Disjoint (B i).interior (B j).interior)
    (hDetour : ∀ i, walkVertices (S i).detour ⊆ C ∪ (B i).interior)
    (hGap : ∀ i, walkVertices (S i).innerGap ⊆ (B i).interior)
    (M : ∀ i, Marks (S i))
    (hConn : (G.induce (C ∪ Set.range A)ᶜ).Connected)
    (hOffFace : ∀ i, ∃ x ∉ C ∪ Set.range A, G.Adj (A i) x) : HasK7Minor G := by
  classical
  let F := C ∪ Set.range A
  let y := (S 0).yLeft
  have hyInner : y ∈ walkVertices (S 0).inner := (S 0).inner.start_mem_support
  have hyD : y ∈ D := hInner 0 ▸ hyInner
  have hyF : y ∉ F := by
    rintro (hy | hy)
    · exact Set.disjoint_left.mp (S 0).rings_disjoint ((hOuter 0).symm ▸ hy) hyInner
    · exact Set.disjoint_left.mp (M 0).inner_avoids_apex hyInner ((hA 0).symm ▸ hy)
  choose start hStart hSees using hOffFace
  have routes (i : Fin 3) :
      ∃ w ∈ D, ∃ p : G.Walk (start i) w, Disjoint (walkVertices p) F ∧
        ∀ z ∈ walkVertices p, z ∈ D → z = w := by
    obtain ⟨p⟩ := hConn ⟨start i, hStart i⟩ ⟨y, hyF⟩
    let incl : G.induce Fᶜ →g G := (SimpleGraph.Embedding.induce Fᶜ).toHom
    let long : G.Walk (start i) y := p.map incl
    have hl : Disjoint (walkVertices long) F := by
      refine Set.disjoint_left.mpr (fun x hx hf => ?_)
      change x ∈ (p.map incl).support at hx
      rw [Walk.support_map] at hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      exact z.property hf
    let ends := (Set.toFinite D).toFinset
    have he (z : V) : z ∈ ends ↔ z ∈ D := Set.Finite.mem_toFinset _
    obtain ⟨w, hw, hw', first⟩ := long.exists_mem_support_forall_mem_support_imp_eq ends
      ⟨y, Finset.mem_filter.mpr ⟨(he _).mpr hyD, long.end_mem_support⟩⟩
    exact ⟨w, (he _).mp hw, long.takeUntil w hw',
      hl.mono_left (fun _ hz => long.support_takeUntil_subset_support hw' hz),
      fun z hz hd => first z ((he _).mpr hd) hz⟩
  choose finish hEnd walk hWalk hFirst using routes
  obtain ⟨k, hr⟩ := exists_sector_and_rerouted_anchors B hDisjoint walk hEnd hFirst hWalk
  choose foot hFoot anchor hAnchor using hr
  apply Links.hasK7Minor (S := S k)
  refine {
    toMarks := M k
    anchorStart := start
    anchorFoot := foot
    anchor := anchor
    anchor_sees := ?_
    anchor_foot := ?_
    anchor_away := ?_
    anchors_avoid_apex := ?_ }
  · intro i
    rw [hA k]
    exact hSees i
  · intro i
    rw [(S k).remainder_eq_inner_diff_gap, hInner k]
    refine ⟨hFoot i, fun hg => ?_⟩
    exact Set.disjoint_left.mp (hAnchor i) (anchor i).end_mem_support (Or.inr (hGap k hg))
  · intro i
    apply (hAnchor i).mono_right
    rintro z (hz | hz)
    · exact Or.inl (Or.inl (hOuter k ▸ hz))
    · exact (hDetour k hz).elim (fun h => Or.inl (Or.inl h)) Or.inr
  · intro i
    rw [hA k]
    exact (hAnchor i).mono_right (Set.subset_union_right.trans Set.subset_union_left)

end RuralStrip

end Paper2
