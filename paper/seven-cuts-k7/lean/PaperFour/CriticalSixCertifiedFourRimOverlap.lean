import PaperFour.FourRimWheelTransportThroughOwnedPaths
import PaperFour.PinnedMinimalInteriorWithoutComponentBound
import PaperFour.TransportMenger
import PaperFour.TransportPaths
import PaperFour.DiskTransfer
import PaperFour.DegreeSum

namespace PaperFour.CriticalSixCertifiedFourRimOverlap
open C21 C21.Graph Finset
open scoped Classical
private theorem overlap_mem_neighbours (G : Graph) (x y : Fin G.n) :
    y ∈ G.neighbours x ↔ G.graph.Adj x y := by
  classical
  have hsym : G.graph.Adj y x ↔ G.graph.Adj x y :=
    ⟨fun h => h.symm, fun h => h.symm⟩
  first
  | rfl
  | solve
    | simp [C21.Graph.neighbours] <;> aesop
    | simp [C21.Graph.neighbours, C21.Graph.graph] at hsym ⊢ <;> aesop
    | simp [C21.Graph.neighbours, C21.Graph.graph, SimpleGraph.fromRel] at hsym ⊢ <;> aesop
    | exact?

private theorem overlap_mem_boundary (G : Graph) (A : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary A ↔ v ∉ A ∧ ∃ a ∈ A, G.graph.Adj a v := by
  classical
  have hswap : (v ∉ A ∧ ∃ a ∈ A, G.graph.Adj v a) ↔
      v ∉ A ∧ ∃ a ∈ A, G.graph.Adj a v := by
    constructor
    · rintro ⟨hv, a, ha, h⟩
      exact ⟨hv, a, ha, h.symm⟩
    · rintro ⟨hv, a, ha, h⟩
      exact ⟨hv, a, ha, h.symm⟩
  first
  | solve
    | simp [C21.Graph.boundary, overlap_mem_neighbours] <;> aesop
    | rw [← hswap] <;> simp [C21.Graph.boundary, overlap_mem_neighbours] <;> aesop
    | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] <;> aesop
    | rw [← hswap] <;>
        simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph] <;> aesop
    | exact?

private theorem overlap_degree (G : Graph) (hconn : KConnected 7 G) (x : Fin G.n) :
    7 ≤ G.deg x := by
  classical
  have hbnd : G.boundary ({x} : Finset (Fin G.n)) = G.neighbours x := by
    ext y
    rw [overlap_mem_boundary, overlap_mem_neighbours]
    constructor
    · rintro ⟨_, a, ha, hadj⟩
      have ha' : a = x := by simpa using ha
      simpa only [ha'] using hadj
    · intro hadj
      refine ⟨?_, x, by simp, hadj⟩
      intro hy
      have hy' : y = x := by simpa using hy
      subst y
      first
      | exact G.graph.loopless.irrefl x hadj
      | exact hadj.ne rfl
      | exact G.graph.ne_of_adj hadj rfl
  have hc : (G.boundary ({x} : Finset (Fin G.n))).card = G.deg x := by
    rw [hbnd]
    first
    | rfl
    | solve
      | simp [C21.Graph.deg, C21.Graph.neighbours, SimpleGraph.degree]
      | exact?
  rw [← hc]
  by_cases hex : ∃ y, y ∉ insert x (G.boundary {x})
  · obtain ⟨y, hy⟩ := hex
    have hyx : y ≠ x := fun h => hy (Finset.mem_insert.mpr (Or.inl h))
    have hyb : y ∉ G.boundary {x} :=
      fun h => hy (Finset.mem_insert.mpr (Or.inr h))
    have hsep : G.Separated ({x} : Finset (Fin G.n)) {y} := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro z hz hzy
        have hzx' : z = x := by simpa using hz
        have hzy' : z = y := by simpa using hzy
        exact hyx (hzy'.symm.trans hzx')
      · intro a ha b hb hadj
        have hb' : b = y := by simpa using hb
        apply hyb
        exact (overlap_mem_boundary G {x} y).mpr
          ⟨by simpa using hyx, a, ha, by simpa only [hb'] using hadj⟩
    exact hconn.2 {x} {y} (by simp) (by simp) hsep
  · have hsub : (univ : Finset (Fin G.n)) ⊆ insert x (G.boundary {x}) := by
      intro y _
      by_contra hy
      exact hex ⟨y, hy⟩
    have hcount : G.n ≤ (insert x (G.boundary {x})).card := by
      simpa using Finset.card_le_card hsub
    have hx : x ∉ G.boundary {x} :=
      fun h => ((overlap_mem_boundary G {x} x).mp h).1 (by simp)
    have hins : (insert x (G.boundary {x})).card ≤ (G.boundary {x}).card + 1 := by
      first
      | exact Finset.card_insert_le _ _
      | rw [Finset.card_insert_of_notMem hx]
      | rw [Finset.card_insert_of_not_mem hx]
      | exact?
    have hn : 7 < G.n := hconn.1
    omega
theorem critical_six_certified_four_rim_overlap : ∀ (G : Graph) (A B : Finset (Fin G.n)) (r s : Fin 4 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → B.Nonempty → 2 ≤ A.card → (G.boundary A).card = 7 → Function.Injective r → Function.Injective s → let R := (univ : Finset (Fin 4)).image r; let S := (univ : Finset (Fin 4)).image s; R ⊆ G.boundary A → S ⊆ G.boundary A → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let wheel := fun (C : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) => let D := (univ : Finset (Fin 4)).image t; let U := C ∪ D; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ C ∨ y ∈ C)) ∨ ∃ i : Fin 4, x = t i ∧ y = t (i + 1)); SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ D, y = some u)); let cert := fun (C : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) (wheel C t) ∧ ¬ C21.IsMinor K33 (wheel C t); (∀ (E : Finset (Fin G.n)) (t : Fin 4 → Fin G.n), Function.Injective t → Disjoint E ((univ : Finset (Fin 4)).image t) → cert E t → let d := fun x : Fin G.n => (E ∩ G.neighbours x).card; (∑ x ∈ E, d x) + 2 * (∑ x ∈ (univ : Finset (Fin 4)).image t, d x) ≤ 6 * E.card + 2) → cert A r → cert A s → 3 ≤ (R ∩ S).card := by
  classical
  intro G A B r s hcrit hconn hsep hB hA hAb hr hs R S hR hS K33 wheel cert
    hbudget hcertR hcertS
  obtain ⟨E, hEA, hE, hEb, _, _, _, hmin, _⟩ :=
    PinnedMinimalInteriorWithoutComponentBound.pinned_minimal_interior_without_component_bound
      G A B ∅ hcrit hconn hsep hB hA hAb (by simp)
  have hminimal : ∀ Z ⊂ E, 2 ≤ Z.card → 7 < (G.boundary Z).card := by
    intro Z hZ hZcard
    exact hmin Z hZ hZcard (by simp)
  obtain ⟨t, u, M, _, hu, htA, huE, hown, hpair, hpaths, _⟩ :=
    TransportPaths.transport_paths G A E hEA hAb hEb hconn
  let k (x : Fin G.n) : Fin 7 :=
    if hx : x ∈ G.boundary A then Classical.choose ((htA x).mp hx) else 0
  have hk (x : Fin G.n) (hx : x ∈ G.boundary A) : t (k x) = x := by
    simpa only [k, dif_pos hx] using Classical.choose_spec ((htA x).mp hx)
  let f : Fin G.n → Fin G.n := fun x => u (k x)
  have hf {x y : Fin G.n} (hx : x ∈ G.boundary A) (hy : y ∈ G.boundary A)
      (hxy : f x = f y) : x = y :=
    (hk x hx).symm.trans ((congrArg t (hu hxy)).trans (hk y hy))
  have hdisE : Disjoint E (G.boundary E) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxb
    exact ((overlap_mem_boundary G E x).mp hxb).1 hx
  let d : Fin G.n → ℕ := fun x => (E ∩ G.neighbours x).card
  have hrim (q : Fin 4 → Fin G.n) (hq : Function.Injective q)
      (hqb : (univ : Finset (Fin 4)).image q ⊆ G.boundary A) (hqc : cert A q) :
      (univ.image (f ∘ q) ⊆ G.boundary E) ∧
      (univ.image (f ∘ q)).card = 4 ∧
      (∑ x ∈ E, d x) + 2 * (∑ x ∈ univ.image (f ∘ q), d x) ≤ 6 * E.card + 2 := by
    have hqA (i : Fin 4) : q i ∈ G.boundary A :=
      hqb (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    let l : Fin 4 → Fin 7 := fun i => k (q i)
    have hlq (i : Fin 4) : t (l i) = q i := hk (q i) (hqA i)
    have hl : Function.Injective l := by
      intro i j hij
      exact hq ((hlq i).symm.trans ((congrArg t hij).trans (hlq j)))
    have hq' : Function.Injective (f ∘ q) := by
      intro i j hij
      exact hl (hu hij)
    have hqE (i : Fin 4) : (f ∘ q) i ∈ G.boundary E :=
      (huE ((f ∘ q) i)).mpr ⟨l i, rfl⟩
    have hsub : univ.image (f ∘ q) ⊆ G.boundary E := by
      intro x hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      rw [← hi]
      exact hqE i
    have hqc' : cert E (f ∘ q) := by
      refine FourRimWheelTransportThroughOwnedPaths.four_rim_wheel_transport_through_owned_paths
        G A E q (f ∘ q) (fun i => M (l i)) hEA hq hq' ?_ ?_ ?_ ?_ hqc
      · intro i
        exact ⟨((overlap_mem_boundary G A (q i)).mp (hqA i)).1,
          ((overlap_mem_boundary G E ((f ∘ q) i)).mp (hqE i)).1⟩
      · intro i
        change q i ∈ M (l i) ∧ u (l i) ∈ M (l i) ∧
          M (l i) ⊆ insert (q i) (A \ E)
        simpa only [hlq i] using hown (l i)
      · intro i j hij
        exact hpair (l i) (l j) (fun h => hij (hl h))
      · intro i
        exact hpaths (l i)
    have hdis : Disjoint E (univ.image (f ∘ q)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxt
      exact (Finset.disjoint_left.mp hdisE) hx (hsub hxt)
    refine ⟨hsub, ?_, hbudget E (f ∘ q) hq' hdis hqc'⟩
    simpa using Finset.card_image_of_injective (univ : Finset (Fin 4)) hq'
  let X := (univ : Finset (Fin 4)).image (f ∘ r)
  let Y := (univ : Finset (Fin 4)).image (f ∘ s)
  obtain ⟨hX, hXcard, hXd⟩ := hrim r hr hR hcertR
  obtain ⟨hY, hYcard, hYd⟩ := hrim s hs hS hcertS
  change (∑ x ∈ E, d x) + 2 * (∑ x ∈ X, d x) ≤ 6 * E.card + 2 at hXd
  change (∑ x ∈ E, d x) + 2 * (∑ x ∈ Y, d x) ≤ 6 * E.card + 2 at hYd
  have hsum : 7 * E.card ≤ (∑ x ∈ E, d x) + ∑ x ∈ G.boundary E, d x :=
    DegreeSum.interior_degree_sum G E (G.boundary E) hdisE (fun _ hx => hx)
      (fun x _ => overlap_degree G hconn x)
  let e := ((∑ x ∈ E, d x) + 1) / 2
  have hsum' : 7 * E.card ≤ 2 * e + ∑ x ∈ G.boundary E, d x := by
    dsimp only [e]
    omega
  have hEulerX : e + (∑ x ∈ X, d x) ≤ 3 * E.card + 1 := by
    dsimp only [e]
    omega
  have hEulerY : e + (∑ x ∈ Y, d x) ≤ 3 * E.card + 1 := by
    dsimp only [e]
    omega
  have hlow : 3 ≤ (X ∩ Y).card :=
    DiskTransfer.disk_transfer G E X Y e hE hEb hminimal
      hX hY hXcard hYcard hsum' hEulerX hEulerY
  have himage (q : Fin 4 → Fin G.n) :
      (univ : Finset (Fin 4)).image (f ∘ q) =
        ((univ : Finset (Fin 4)).image q).image f := by
    simp only [Finset.image_image, Function.comp_def]
  have hXY : X ∩ Y = (R ∩ S).image f := by
    rw [show X = R.image f from himage r, show Y = S.image f from himage s]
    ext z
    constructor
    · intro hz
      obtain ⟨hzR, hzS⟩ := Finset.mem_inter.mp hz
      obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hzR
      obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzS
      have hxy : x = y := hf (hR hx) (hS hy) (hxz.trans hyz.symm)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxy.symm ▸ hy⟩, hxz⟩
    · intro hz
      obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hz
      obtain ⟨hxR, hxS⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxR, hxz⟩, Finset.mem_image.mpr ⟨x, hxS, hxz⟩⟩
  rw [hXY] at hlow
  exact hlow.trans Finset.card_image_le

end PaperFour.CriticalSixCertifiedFourRimOverlap

#print axioms PaperFour.CriticalSixCertifiedFourRimOverlap.critical_six_certified_four_rim_overlap
