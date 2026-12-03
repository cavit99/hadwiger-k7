module

public import Paper2.ExtBridges.MaderDensity
import Paper2.ExtBridges.MaderFinite.Local7
import Paper2.ExtBridges.MaderFinite.Local8
import Paper2.ExtBridges.MaderFinite.Local9
import Paper2.ExtBridges.MaderFinite.Level0
import Paper2.ExtBridges.MaderFinite.Level1
import Paper2.ExtBridges.MaderFinite.Level2
import Paper2.ExtBridges.MaderFinite.Level3
import Paper2.ExtBridges.MaderFinite.Level4
import Paper2.ExtBridges.MaderFinite.Level5
import Paper2.ExtBridges.MaderFinite.Level6
import Paper2.ExtBridges.MaderFinite.Level7
import Paper2.ExtBridges.MaderFinite.Level8

public section

namespace Paper2.ExtBridges

open SimpleGraph Set MaderFinite

private def extensionLayer : ℕ → List ExtensionRow
  | 0 => level0
  | 1 => level1
  | 2 => level2
  | 3 => level3
  | 4 => level4
  | 5 => level5
  | 6 => level6
  | 7 => level7
  | 8 => level8
  | _ => []

private theorem extensionLayer_parents (n : ℕ) (hn : n < 9) :
    (extensionLayer n).map Prod.fst = (representatives n).toList := by
  interval_cases n
  · exact level0_parents
  · exact level1_parents
  · exact level2_parents
  · exact level3_parents
  · exact level4_parents
  · exact level5_parents
  · exact level6_parents
  · exact level7_parents
  · exact level8_parents

private theorem extensionLayer_checked (n : ℕ) (hn : n < 9) :
    checkRows n (representatives (n + 1)) (extensionLayer n) = true := by
  interval_cases n
  · exact level0_checked
  · exact level1_checked
  · exact level2_checked
  · exact level3_checked
  · exact level4_checked
  · exact level5_checked
  · exact level6_checked
  · exact level7_checked
  · exact level8_checked

private def localLayer : ℕ → List LocalRow
  | 7 => local7
  | 8 => local8
  | 9 => local9
  | _ => []

private theorem localLayer_checked (n : ℕ) (hn : 7 ≤ n) (hN : n ≤ 9) :
    checkLocalRows n (localLayer n) = true := by
  interval_cases n
  · exact local7_checked
  · exact local8_checked
  · exact local9_checked

private theorem localLayer_codes (n : ℕ) (hn : 7 ≤ n) (hN : n ≤ 9) :
    (localLayer n).map Prod.fst = (representatives n).toList := by
  interval_cases n
  · exact local7_codes
  · exact local8_codes
  · exact local9_codes

private theorem commonNeighbours_of_iso {U V : Type} {H : SimpleGraph U} {K : SimpleGraph V}
    (e : H ≃g K) (u v : U) :
    (K.commonNeighbors (e u) (e v)).ncard = (H.commonNeighbors u v).ncard := by
  have h : e '' H.commonNeighbors u v = K.commonNeighbors (e u) (e v) := by
    ext x
    constructor
    · rintro ⟨w, ⟨hu, hv⟩, rfl⟩
      exact ⟨e.map_rel_iff.mpr hu, e.map_rel_iff.mpr hv⟩
    · intro hx
      obtain ⟨w, rfl⟩ := e.surjective x
      exact ⟨w, ⟨e.map_rel_iff.mp hx.1, e.map_rel_iff.mp hx.2⟩, rfl⟩
  rw [← h, Set.ncard_image_of_injective _ e.injective]

private def attachmentIso {U V : Type} {H : SimpleGraph U} {K : SimpleGraph V}
    (e : H ≃g K) (S : Set U) :
    addNeighbourhoodAttachments H S ≃g addNeighbourhoodAttachments K (e '' S) := by
  refine ⟨Equiv.sumCongr e.toEquiv (Equiv.refl _), ?_⟩
  intro a b
  have imageMember (x : U) : e x ∈ e '' S ↔ x ∈ S :=
    e.injective.mem_set_image
  rcases a with a | a <;> rcases b with b | b
  · exact e.map_rel_iff
  · exact or_congr Iff.rfl (imageMember a)
  · exact or_congr Iff.rfl (imageMember b)
  · rfl

private theorem edgeCount_induce_image_eq {U V : Type} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {K : SimpleGraph V} (e : H ≃g K) (S : Set U) :
    edgeCount (K.induce (e '' S)) = edgeCount (H.induce S) := by
  classical
  let eS : S ≃ (e '' S : Set V) := Equiv.Set.image e S e.injective
  let g : H.induce S ≃g K.induce (e '' S) := ⟨eS, by
    intro x y
    change K.Adj (e x.val) (e y.val) ↔ H.Adj x.val y.val
    exact e.map_rel_iff⟩
  exact (Nat.card_coe_set_eq _).symm.trans
    ((Nat.card_congr g.mapEdgeSet.symm).trans (Nat.card_coe_set_eq _))

/-- The finite neighbourhood tests following the argument of Albar and
Gonçalves. The kernel checks both catalogue coverage and the certificates
on every retained representative. -/
theorem mader_neighbourhoodTests : MaderNeighbourhoodTests := by
  intro W _ H hW hN hmin hfree
  classical
  let n := Fintype.card W
  let eq := Fintype.equivFin W
  let J := H.map eq.toEmbedding
  let e : H ≃g J := SimpleGraph.Iso.map eq H
  have hJ (j : Fin n) : Jᶜ.degree j ≤ 3 := by
    obtain ⟨i, rfl⟩ := e.surjective j
    have hd := hmin i
    rw [degree, ncard_neighborSet] at hd
    have hc := J.degree_compl (v := e i)
    rw [e.degree_eq, Fintype.card_fin] at hc
    omega
  have hbase : 0 ∈ (representatives 0).toList := by decide
  obtain ⟨a, ha, ⟨f⟩⟩ := catalogue_covers representatives extensionLayer
    hbase extensionLayer_parents extensionLayer_checked hN J hJ
  let g : H ≃g graph n a := e.trans f
  have minG : MinDegree (graph n a) 5 := by
    intro j
    obtain ⟨i, rfl⟩ := g.surjective j
    have hd := hmin i
    simpa only [degree, ncard_neighborSet, g.degree_eq] using hd
  have freeG : ¬ IsMinor (clique 6) (graph n a) :=
    fun M => hfree (minor_map g.symm.toHom g.symm.injective M)
  rw [← localLayer_codes n hW hN] at ha
  obtain ⟨⟨a', six, seven⟩, hr, he⟩ := List.mem_map.mp ha
  change a' = a at he
  subst a'
  have hcheck := List.all_eq_true.mp (localLayer_checked n hW hN) _ hr
  obtain ⟨hheavy, hboundary⟩ := witnesses_of_checkLocal hcheck (by omega) minG freeG
  constructor
  · intro u v hu hv
    apply g.injective
    apply hheavy
    · intro z haz
      obtain ⟨w, rfl⟩ := g.surjective z
      rw [commonNeighbours_of_iso g]
      exact hu w (g.map_rel_iff.mp haz)
    · intro z haz
      obtain ⟨w, rfl⟩ := g.surjective z
      rw [commonNeighbours_of_iso g]
      exact hv w (g.map_rel_iff.mp haz)
  · intro S hS
    let iso := attachmentIso g S
    have hT : ¬ HasK7Minor (addNeighbourhoodAttachments (graph n a) (g '' S)) :=
      fun M => hS (minor_map iso.symm.toHom iso.symm.injective M)
    have hb := hboundary (g '' S) hT
    rwa [Set.ncard_image_of_injective _ g.injective, edgeCount_induce_image_eq g] at hb

/-- Mader's extremal bound for finite simple (K_7)-minor-free graphs. -/
theorem mader1968a {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 5 ≤ n) (hfree : ¬ HasK7Minor G) :
    edgeCount G ≤ 5 * n - 15 :=
  mader1968a_of_neighbourhoodTests mader_neighbourhoodTests G hn hfree

end Paper2.ExtBridges
