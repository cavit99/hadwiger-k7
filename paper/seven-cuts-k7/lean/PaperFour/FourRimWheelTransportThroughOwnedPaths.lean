import PaperFour.IncidentMinorRestrictsToSupportedHost
import PaperFour.TransportPaths
import PaperFour.ConnectedBags
import PaperFour.BagModel

namespace PaperFour.FourRimWheelTransportThroughOwnedPaths
open C21 C21.Graph Finset
open scoped Classical
private abbrev fourRimRoots (G : Graph) (t : Fin 4 → Fin G.n) : Finset (Fin G.n) :=
  (univ : Finset (Fin 4)).image t

private def fourRimBase (G : Graph) (C : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) :
    SimpleGraph (Fin G.n) :=
  let U := C ∪ fourRimRoots G t
  SimpleGraph.fromRel (fun x y =>
    (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ C ∨ y ∈ C)) ∨
      ∃ i : Fin 4, x = t i ∧ y = t (i + 1))

private def fourRimWheel (G : Graph) (C : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) :
    SimpleGraph (Option (Fin G.n)) :=
  SimpleGraph.fromRel (fun x y =>
    (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ (fourRimBase G C t).Adj u v) ∨
      (x = none ∧ ∃ u ∈ fourRimRoots G t, y = some u))

private theorem fourRim_fromRel_adj {V : Type} (R : V → V → Prop) (x y : V) :
    (SimpleGraph.fromRel R).Adj x y ↔ x ≠ y ∧ (R x y ∨ R y x) := by
  first
  | rfl
  | exact and_comm
  | simp [SimpleGraph.fromRel, and_comm, or_comm]

private theorem fourRim_root_mem (G : Graph) (t : Fin 4 → Fin G.n) (i : Fin 4) :
    t i ∈ fourRimRoots G t :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem fourRim_wheel_some (G : Graph) (C : Finset (Fin G.n))
    (t : Fin 4 → Fin G.n) {x y : Fin G.n} (h : (fourRimBase G C t).Adj x y) :
    (fourRimWheel G C t).Adj (some x) (some y) := by
  unfold fourRimWheel
  apply (fourRim_fromRel_adj _ _ _).mpr
  exact ⟨fun he => h.ne (Option.some.inj he), Or.inl (Or.inl ⟨x, y, rfl, rfl, h⟩)⟩

private theorem fourRim_wheel_actual (G : Graph) (C : Finset (Fin G.n))
    (t : Fin 4 → Fin G.n) {x y : Fin G.n}
    (hx : x ∈ C ∪ fourRimRoots G t) (hy : y ∈ C ∪ fourRimRoots G t)
    (e : G.graph.Adj x y) (hC : x ∈ C ∨ y ∈ C) :
    (fourRimWheel G C t).Adj (some x) (some y) := by
  apply fourRim_wheel_some
  unfold fourRimBase
  exact (fourRim_fromRel_adj _ _ _).mpr ⟨e.ne, Or.inl (Or.inl ⟨hx, hy, e, hC⟩)⟩

private theorem fourRim_wheel_rim (G : Graph) (C : Finset (Fin G.n))
    (t : Fin 4 → Fin G.n) (i : Fin 4) (hne : t i ≠ t (i + 1)) :
    (fourRimWheel G C t).Adj (some (t i)) (some (t (i + 1))) := by
  apply fourRim_wheel_some
  unfold fourRimBase
  exact (fourRim_fromRel_adj _ _ _).mpr ⟨hne, Or.inl (Or.inr ⟨i, rfl, rfl⟩)⟩

private theorem fourRim_wheel_spoke (G : Graph) (C : Finset (Fin G.n))
    (t : Fin 4 → Fin G.n) (i : Fin 4) :
    (fourRimWheel G C t).Adj none (some (t i)) := by
  unfold fourRimWheel
  apply (fourRim_fromRel_adj _ _ _).mpr
  exact ⟨by simp, Or.inl (Or.inr ⟨rfl, t i, fourRim_root_mem G t i, rfl⟩)⟩

private theorem fourRim_owned_path (G : Graph) (A E P : Finset (Fin G.n))
    (r : Fin 4 → Fin G.n) (i : Fin 4) (hP : P ⊆ insert (r i) (A \ E))
    {x y : Fin G.n} (p : Within G.graph (fun v => v ∈ P) x y) :
    Within (fourRimWheel G A r) (fun z => ∃ v ∈ P, z = some v) (some x) (some y) := by
  have hU (v : Fin G.n) (hv : v ∈ P) : v ∈ A ∪ fourRimRoots G r := by
    rcases Finset.mem_insert.mp (hP hv) with he | hv'
    · exact Finset.mem_union.mpr (Or.inr (he.symm ▸ fourRim_root_mem G r i))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hv').1)
  have hroot (v : Fin G.n) (hv : v ∈ P) (hvA : v ∉ A) : v = r i := by
    rcases Finset.mem_insert.mp (hP hv) with he | hv'
    · exact he
    · exact (hvA (Finset.mem_sdiff.mp hv').1).elim
  have hedge {u v : Fin G.n} (hu : u ∈ P) (hv : v ∈ P) (e : G.graph.Adj u v) :
      (fourRimWheel G A r).Adj (some u) (some v) := by
    apply fourRim_wheel_actual G A r (hU u hu) (hU v hv) e
    by_cases huA : u ∈ A
    · exact Or.inl huA
    by_cases hvA : v ∈ A
    · exact Or.inr hvA
    exact (e.ne ((hroot u hu huA).trans (hroot v hv hvA).symm)).elim
  induction p with
  | refl hx => exact .refl ⟨_, hx, rfl⟩
  | step q e hz ih => exact .step ih (hedge q.finish hz e) ⟨_, hz, rfl⟩
private def fourRimActive (G : Graph) (C : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) :
    Set (Option (Fin G.n)) :=
  fun x => x = none ∨ ∃ v ∈ C ∪ fourRimRoots G t, x = some v

private theorem fourRim_active_minor (G : Graph) (A E : Finset (Fin G.n))
    (r s : Fin 4 → Fin G.n) (M : Fin 4 → Finset (Fin G.n))
    (hEA : E ⊆ A) (hr : Function.Injective r) (hs : Function.Injective s)
    (hM : ∀ i, r i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (r i) (A \ E))
    (hrA : ∀ i, r i ∉ A) (hd : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hc : ∀ i, ∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y) :
    IsMinor ((fourRimWheel G E s).induce (fourRimActive G E s)) (fourRimWheel G A r) := by
  let Single : Option (Fin G.n) → Prop := fun x => x = none ∨ ∃ v ∈ E, x = some v
  let B : Option (Fin G.n) → Option (Fin G.n) → Prop := fun x z =>
    (x = z ∧ Single x) ∨ ∃ i : Fin 4, x = some (s i) ∧ ∃ v ∈ M i, z = some v
  have outsideE (i : Fin 4) {v : Fin G.n} (hv : v ∈ M i) : v ∉ E := by
    rcases Finset.mem_insert.mp ((hM i).2.2 hv) with he | he
    · intro hvE
      exact hrA i (he ▸ hEA hvE)
    · exact (Finset.mem_sdiff.mp he).2
  have notSingle (i : Fin 4) {v : Fin G.n} (hv : v ∈ M i) : ¬ Single (some v) := by
    rintro (he | ⟨u, hu, he⟩)
    · simp at he
    · exact outsideE i hv ((Option.some.inj he).symm ▸ hu)
  have classify {x : Option (Fin G.n)} (hx : x ∈ fourRimActive G E s) :
      Single x ∨ ∃ i : Fin 4, x = some (s i) := by
    rcases hx with he | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl he)
    rcases Finset.mem_union.mp hv with hvE | hvS
    · exact Or.inl (Or.inr ⟨v, hvE, he⟩)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvS
      exact Or.inr ⟨i, he.trans (congrArg some hi.symm)⟩
  have selfBag {x : Option (Fin G.n)} (hx : x ∈ fourRimActive G E s) : B x x := by
    rcases classify hx with hx' | ⟨i, hi⟩
    · exact Or.inl ⟨rfl, hx'⟩
    · exact Or.inr ⟨i, hi, s i, (hM i).2.1, hi⟩
  have singleEq {x z : Option (Fin G.n)} (hx : Single x) (hz : B x z) : x = z := by
    rcases hz with ⟨he, _⟩ | ⟨i, hi, _⟩
    · exact he
    · exact (notSingle i (hM i).2.1 (hi ▸ hx)).elim
  have rootPath (i : Fin 4) {x z : Option (Fin G.n)} (hi : x = some (s i))
      (hz : B x z) : ∃ v ∈ M i, z = some v := by
    rcases hz with ⟨_, hsingle⟩ | ⟨j, hj, hjz⟩
    · exact (notSingle i (hM i).2.1 (hi ▸ hsingle)).elim
    · have hij : i = j := hs (Option.some.inj (hi.symm.trans hj))
      rw [hij]
      exact hjz
  have exclusiveBag {x y z : Option (Fin G.n)} (hx : B x z) (hy : B y z) : x = y := by
    rcases hx with ⟨ex, hx⟩ | ⟨i, ei, u, hu, eu⟩
    · rcases hy with ⟨ey, _⟩ | ⟨j, ej, v, hv, ev⟩
      · exact ex.trans ey.symm
      · exact (notSingle j hv ((ex.trans ev) ▸ hx)).elim
    · rcases hy with ⟨ey, hy⟩ | ⟨j, ej, v, hv, ev⟩
      · exact (notSingle i hu ((ey.trans eu) ▸ hy)).elim
      · have huv : u = v := Option.some.inj (eu.symm.trans ev)
        have hij : i = j := by
          by_contra hne
          exact Finset.disjoint_left.mp (hd i j hne) hu (huv.symm ▸ hv)
        exact ei.trans ((congrArg (fun k => some (s k)) hij).trans ej.symm)
  have oldMem {v : Fin G.n} (hv : v ∈ E ∪ fourRimRoots G s) :
      v ∈ A ∪ fourRimRoots G r := by
    rcases Finset.mem_union.mp hv with hvE | hvS
    · exact Finset.mem_union.mpr (Or.inl (hEA hvE))
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvS
      have hvM : v ∈ M i := hi ▸ (hM i).2.1
      rcases Finset.mem_insert.mp ((hM i).2.2 hvM) with he | he
      · exact Finset.mem_union.mpr (Or.inr (he.symm ▸ fourRim_root_mem G r i))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp he).1)
  let Link (x y : Option (Fin G.n)) : Prop :=
    ∃ u v, B x u ∧ B y v ∧ (fourRimWheel G A r).Adj u v
  have flipLink {x y : Option (Fin G.n)} (h : Link x y) : Link y x := by
    obtain ⟨u, v, hu, hv, e⟩ := h
    exact ⟨v, u, hv, hu, e.symm⟩
  let Q (u v : Fin G.n) : Prop :=
    (u ∈ E ∪ fourRimRoots G s ∧ v ∈ E ∪ fourRimRoots G s ∧
      G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
    ∃ i : Fin 4, u = s i ∧ v = s (i + 1)
  have baseLink {u v : Fin G.n} (hne : u ≠ v) (h : Q u v) : Link (some u) (some v) := by
    rcases h with ⟨hu, hv, e, hE⟩ | ⟨i, eu, ev⟩
    · have hA : u ∈ A ∨ v ∈ A := hE.elim (fun hu' => Or.inl (hEA hu'))
          (fun hv' => Or.inr (hEA hv'))
      exact ⟨some u, some v, selfBag (Or.inr ⟨u, hu, rfl⟩),
        selfBag (Or.inr ⟨v, hv, rfl⟩), fourRim_wheel_actual G A r (oldMem hu) (oldMem hv) e hA⟩
    · have hrr : r i ≠ r (i + 1) := by
        intro he
        exact hne (eu.trans ((congrArg s (hr he)).trans ev.symm))
      exact ⟨some (r i), some (r (i + 1)),
        Or.inr ⟨i, congrArg some eu, r i, (hM i).1, rfl⟩,
        Or.inr ⟨i + 1, congrArg some ev, r (i + 1), (hM (i + 1)).1, rfl⟩,
        fourRim_wheel_rim G A r i hrr⟩
  let R (x y : Option (Fin G.n)) : Prop :=
    (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ (fourRimBase G E s).Adj u v) ∨
    (x = none ∧ ∃ u ∈ fourRimRoots G s, y = some u)
  have forward {x y : Option (Fin G.n)} (h : R x y) : Link x y := by
    rcases h with ⟨u, v, hx, hy, e⟩ | ⟨hx, v, hv, hy⟩
    · rw [hx, hy]
      have e' : (SimpleGraph.fromRel Q).Adj u v := e
      rcases (fourRim_fromRel_adj Q u v).mp e' with ⟨hne, huv | hvu⟩
      · exact baseLink hne huv
      · exact flipLink (baseLink (Ne.symm hne) hvu)
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
      exact ⟨none, some (r i), Or.inl ⟨hx, Or.inl hx⟩,
        Or.inr ⟨i, hy.trans (congrArg some hi.symm), r i, (hM i).1, rfl⟩,
        fourRim_wheel_spoke G A r i⟩
  refine ⟨{ bag := fun x => B x.val, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }⟩
  · intro x
    exact ⟨x.val, selfBag x.property⟩
  · intro x y z hx hy
    exact Subtype.ext (exclusiveBag hx hy)
  · intro x u v hu hv
    rcases classify x.property with hx | ⟨i, hi⟩
    · rw [← singleEq hx hu, ← singleEq hx hv]
      exact .refl (selfBag x.property)
    · obtain ⟨a, ha, eu⟩ := rootPath i hi hu
      obtain ⟨b, hb, ev⟩ := rootPath i hi hv
      rw [eu, ev]
      exact (fourRim_owned_path G A E (M i) r i (hM i).2.2 (hc i a ha b hb)).mono
        (fun z hz => Or.inr ⟨i, hi, hz⟩)
  · intro x y e
    have e' : (SimpleGraph.fromRel R).Adj x.val y.val := e
    rcases (fourRim_fromRel_adj R x.val y.val).mp e' with ⟨_, hxy | hyx⟩
    · exact forward hxy
    · exact flipLink (forward hyx)
private theorem fourRim_wheel_supported (G : Graph) (C : Finset (Fin G.n))
    (t : Fin 4 → Fin G.n) (x y : Option (Fin G.n))
    (e : (fourRimWheel G C t).Adj x y) :
    x ∈ fourRimActive G C t ∧ y ∈ fourRimActive G C t := by
  let U := C ∪ fourRimRoots G t
  let Q (u v : Fin G.n) : Prop :=
    (u ∈ U ∧ v ∈ U ∧ G.graph.Adj u v ∧ (u ∈ C ∨ v ∈ C)) ∨
      ∃ i : Fin 4, u = t i ∧ v = t (i + 1)
  have baseForward {u v : Fin G.n} (h : Q u v) : u ∈ U ∧ v ∈ U := by
    rcases h with ⟨hu, hv, _, _⟩ | ⟨i, hu, hv⟩
    · exact ⟨hu, hv⟩
    · rw [hu, hv]
      exact ⟨Finset.mem_union.mpr (Or.inr (fourRim_root_mem G t i)),
        Finset.mem_union.mpr (Or.inr (fourRim_root_mem G t (i + 1)))⟩
  let R (a b : Option (Fin G.n)) : Prop :=
    (∃ u v : Fin G.n, a = some u ∧ b = some v ∧ (fourRimBase G C t).Adj u v) ∨
      (a = none ∧ ∃ u ∈ fourRimRoots G t, b = some u)
  have forward {a b : Option (Fin G.n)} (h : R a b) :
      a ∈ fourRimActive G C t ∧ b ∈ fourRimActive G C t := by
    rcases h with ⟨u, v, ha, hb, huv⟩ | ⟨ha, u, hu, hb⟩
    · have huv' : (SimpleGraph.fromRel Q).Adj u v := huv
      have hm : u ∈ U ∧ v ∈ U := by
        rcases (fourRim_fromRel_adj Q u v).mp huv' with ⟨_, h | h⟩
        · exact baseForward h
        · exact (baseForward h).symm
      exact ⟨Or.inr ⟨u, hm.1, ha⟩, Or.inr ⟨v, hm.2, hb⟩⟩
    · exact ⟨Or.inl ha, Or.inr ⟨u, Finset.mem_union.mpr (Or.inr hu), hb⟩⟩
  have e' : (SimpleGraph.fromRel R).Adj x y := e
  rcases (fourRim_fromRel_adj R x y).mp e' with ⟨_, h | h⟩
  · exact forward h
  · exact (forward h).symm

private theorem fourRim_minor_compose {α β γ : Type}
    {K : SimpleGraph α} {H : SimpleGraph β} {J : SimpleGraph γ}
    (hKH : IsMinor K H) (hHJ : IsMinor H J) : IsMinor K J := by
  first
  | exact C21.IsMinor.trans hKH hHJ
  | rcases hKH with ⟨P⟩
    rcases hHJ with ⟨Q⟩
    let B (i : α) (z : γ) : Prop := ∃ x : β, P.bag i x ∧ Q.bag x z
    have withinBag (i : α) {x y : β} (p : Within H (P.bag i) x y) :
        ∀ u v : γ, Q.bag x u → Q.bag y v → Within J (B i) u v := by
      induction p with
      | refl hx =>
        intro u v hu hv
        exact (Q.connected hu hv).mono (fun z hz => ⟨_, hx, hz⟩)
      | step q e hy ih =>
        intro u v hu hv
        obtain ⟨a, b, ha, hb, hab⟩ := Q.contact e
        have p₁ : Within J (B i) u b := .step (ih u a hu ha) hab ⟨_, hy, hb⟩
        have p₂ : Within J (B i) b v :=
          (Q.connected hb hv).mono (fun z hz => ⟨_, hy, hz⟩)
        exact p₁.trans p₂
    refine ⟨{ bag := B, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ }⟩
    · intro i
      obtain ⟨x, hx⟩ := P.inhabited i
      obtain ⟨z, hz⟩ := Q.inhabited x
      exact ⟨z, x, hx, hz⟩
    · intro i j z hi hj
      obtain ⟨x, hx, hxz⟩ := hi
      obtain ⟨y, hy, hyz⟩ := hj
      have hxy : x = y := Q.exclusive hxz hyz
      exact P.exclusive hx (hxy.symm ▸ hy)
    · intro i u v hu hv
      obtain ⟨x, hx, hxu⟩ := hu
      obtain ⟨y, hy, hyv⟩ := hv
      exact withinBag i (P.connected hx hy) u v hxu hyv
    · intro i j e
      obtain ⟨x, y, hx, hy, hxy⟩ := P.contact e
      obtain ⟨u, v, hu, hv, huv⟩ := Q.contact hxy
      exact ⟨u, v, ⟨x, hx, hu⟩, ⟨y, hy, hv⟩, huv⟩

theorem four_rim_wheel_transport_through_owned_paths : ∀ (G : Graph) (A E : Finset (Fin G.n)) (r s : Fin 4 → Fin G.n) (M : Fin 4 → Finset (Fin G.n)), E ⊆ A → Function.Injective r → Function.Injective s → (∀ i : Fin 4, r i ∉ A ∧ s i ∉ E) → (∀ i : Fin 4, r i ∈ M i ∧ s i ∈ M i ∧ M i ⊆ insert (r i) (A \ E)) → (∀ i j : Fin 4, i ≠ j → Disjoint (M i) (M j)) → (∀ i : Fin 4, ∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (J : SimpleGraph (Option (Fin G.n))) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J; let wheel := fun (C : Finset (Fin G.n)) (t : Fin 4 → Fin G.n) => let S := (univ : Finset (Fin 4)).image t; let U := C ∪ S; let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n => (x ∈ U ∧ y ∈ U ∧ G.graph.Adj x y ∧ (x ∈ C ∨ y ∈ C)) ∨ ∃ i : Fin 4, x = t i ∧ y = t (i + 1)); SimpleGraph.fromRel (fun x y : Option (Fin G.n) => (∃ u v : Fin G.n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u)); planar (wheel A r) → planar (wheel E s) := by
  intro G A E r s M hEA hr hs hout hM hd hc
  let K33 : SimpleGraph (Fin 6) :=
    SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val)
  change
    (¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (fourRimWheel G A r) ∧
      ¬ IsMinor K33 (fourRimWheel G A r)) →
    (¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (fourRimWheel G E s) ∧
      ¬ IsMinor K33 (fourRimWheel G E s))
  intro hplanar
  have transport {V : Type} (K : SimpleGraph V) (hK : ∀ a, ∃ b, K.Adj a b)
      (h : IsMinor K (fourRimWheel G E s)) : IsMinor K (fourRimWheel G A r) := by
    have h' := PaperFour.IncidentMinorRestrictsToSupportedHost.incident_minor_restricts_to_supported_host
      V (Option (Fin G.n)) K (fourRimWheel G E s) (fourRimActive G E s)
      hK (fourRim_wheel_supported G E s) h
    exact fourRim_minor_compose h'
      (fourRim_active_minor G A E r s M hEA hr hs hM (fun i => (hout i).1) hd hc)
  refine ⟨fun h => hplanar.1 (transport _ ?_ h), fun h => hplanar.2 (transport K33 ?_ h)⟩
  · intro a
    by_cases ha : a = 0
    · refine ⟨1, ?_⟩
      change a ≠ 1
      rw [ha]
      decide
    · exact ⟨0, ha⟩
  · intro a
    by_cases ha : a.val < 3
    · refine ⟨3, ?_⟩
      change (SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val)).Adj a 3
      apply (fourRim_fromRel_adj _ _ _).mpr
      refine ⟨?_, Or.inl ⟨ha, by decide⟩⟩
      intro he
      have hv := congrArg Fin.val he
      change a.val = 3 at hv
      omega
    · refine ⟨0, ?_⟩
      change (SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val)).Adj a 0
      apply (fourRim_fromRel_adj _ _ _).mpr
      refine ⟨?_, Or.inr ⟨by decide, by omega⟩⟩
      intro he
      have hv := congrArg Fin.val he
      change a.val = 0 at hv
      omega

end PaperFour.FourRimWheelTransportThroughOwnedPaths

#print axioms PaperFour.FourRimWheelTransportThroughOwnedPaths.four_rim_wheel_transport_through_owned_paths
