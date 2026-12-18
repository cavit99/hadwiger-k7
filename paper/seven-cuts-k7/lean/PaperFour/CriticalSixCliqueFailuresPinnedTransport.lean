import PaperFour.PinnedMinimalInteriorWithoutComponentBound
import PaperFour.TransportMenger
import PaperFour.TransportPaths
import PaperFour.SidePath

namespace PaperFour.CriticalSixCliqueFailuresPinnedTransport
open C21 C21.Graph Finset
open scoped Classical
private def pinnedLinked (G : Graph) (U Z : Finset (Fin G.n))
    (a b c d : Fin G.n) : Prop :=
  ∃ X Y : Finset (Fin G.n),
    X ⊆ U ∪ Z ∧ Y ⊆ U ∪ Z ∧ Disjoint X Y ∧
      X ∩ Z = {a, b} ∧ Y ∩ Z = {c, d} ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)

private theorem pinnedBoundarySpec (G : Graph) (S : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary S ↔ v ∉ S ∧ ∃ a ∈ S, G.graph.Adj a v := by
  classical
  have flip : ∀ a b, G.graph.Adj a b → G.graph.Adj b a :=
    fun _ _ h => h.symm
  first
  | exact mem_vertexBoundary G.graph S v
  | rw [C21.Graph.mem_boundary] <;> aesop
  | simp only [C21.Graph.boundary, C21.Graph.neighbours, mem_sdiff,
      mem_biUnion, mem_filter, mem_univ, true_and] <;> aesop
  | simp [C21.Graph.boundary, C21.Graph.neighbours, C21.Graph.graph,
      vertexBoundary] <;> aesop
  | exact?

private theorem pinnedLinkedLift (G : Graph) (A E T Z : Finset (Fin G.n))
    (t σ : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n))
    (ht : ∀ v, v ∈ T ↔ ∃ i, t i = v) (hsZ : ∀ i, σ i ∈ Z)
    (hsinj : Function.Injective σ)
    (hM : ∀ i, t i ∈ M i ∧ σ i ∈ M i ∧ M i ⊆ A ∪ T)
    (hMT : ∀ i v, v ∈ M i → v ∈ T → v = t i)
    (hMZ : ∀ i v, v ∈ M i → v ∈ E ∪ Z → v = σ i)
    (hd : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hc : ∀ i, ∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v)
    (hEZAT : E ∪ Z ⊆ A ∪ T)
    (a b c d : Fin 7) :
    pinnedLinked G E Z (σ a) (σ b) (σ c) (σ d) →
      pinnedLinked G A T (t a) (t b) (t c) (t d) := by
  classical
  let L (X : Finset (Fin G.n)) :=
    X ∪ (univ.filter (fun i => σ i ∈ X)).biUnion M
  have hL (X : Finset (Fin G.n)) (v : Fin G.n) :
      v ∈ L X ↔ v ∈ X ∨ ∃ i, σ i ∈ X ∧ v ∈ M i := by
    simp [L]
  have hsub (X : Finset (Fin G.n)) (hX : X ⊆ E ∪ Z) : L X ⊆ A ∪ T := by
    intro v hv
    rcases (hL X v).mp hv with hv | ⟨i, _, hv⟩
    · exact hEZAT (hX hv)
    · exact (hM i).2.2 hv
  have hconn (X : Finset (Fin G.n))
      (hX : ∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) :
      ∀ u ∈ L X, ∀ v ∈ L X, Within G.graph (fun z => z ∈ L X) u v := by
    have anchor : ∀ u ∈ L X, ∃ x ∈ X, Within G.graph (fun z => z ∈ L X) x u := by
      intro u hu
      rcases (hL X u).mp hu with huX | ⟨i, hi, huM⟩
      · exact ⟨u, huX, .refl hu⟩
      · exact ⟨σ i, hi, (hc i _ (hM i).2.1 _ huM).mono
          (fun z hz => (hL X z).mpr (Or.inr ⟨i, hi, hz⟩))⟩
    intro u hu v hv
    obtain ⟨x, hx, hxu⟩ := anchor u hu
    obtain ⟨y, hy, hyv⟩ := anchor v hv
    exact hxu.reverse.trans (((hX x hx y hy).mono
      (fun z hz => (hL X z).mpr (Or.inl hz))).trans hyv)
  have htrace (X : Finset (Fin G.n)) (hX : X ⊆ E ∪ Z) (i j : Fin 7)
      (hpair : X ∩ Z = {σ i, σ j}) : L X ∩ T = {t i, t j} := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvL, hvT⟩ := mem_inter.mp hv
      obtain ⟨k, hkX, hvM⟩ : ∃ k, σ k ∈ X ∧ v ∈ M k := by
        rcases (hL X v).mp hvL with hvX | ⟨k, hkX, hvM⟩
        · obtain ⟨k, hk⟩ := (ht v).mp hvT
          have hvM : v ∈ M k := hk ▸ (hM k).1
          exact ⟨k, (hMZ k v hvM (hX hvX)) ▸ hvX, hvM⟩
        · exact ⟨k, hkX, hvM⟩
      have hk : σ k ∈ ({σ i, σ j} : Finset (Fin G.n)) := by
        rw [← hpair]
        exact mem_inter.mpr ⟨hkX, hsZ k⟩
      rw [hMT k v hvM hvT]
      rcases mem_insert.mp hk with hk | hk
      · simp [hsinj hk]
      · simp [hsinj (mem_singleton.mp hk)]
    · intro hv
      have add (k : Fin 7) (hk : σ k ∈ ({σ i, σ j} : Finset (Fin G.n))) :
          t k ∈ L X ∩ T := by
        rw [← hpair] at hk
        exact mem_inter.mpr
          ⟨(hL X _).mpr (Or.inr ⟨k, (mem_inter.mp hk).1, (hM k).1⟩),
            (ht _).mpr ⟨k, rfl⟩⟩
      rcases mem_insert.mp hv with hv | hv
      · rw [hv]
        exact add i (by simp)
      · rw [mem_singleton.mp hv]
        exact add j (by simp)
  intro h
  obtain ⟨X, Y, hX, hY, hXY, hXa, hYc, hXc, hYc'⟩ := h
  refine ⟨L X, L Y, hsub X hX, hsub Y hY, ?_, htrace X hX a b hXa,
    htrace Y hY c d hYc, hconn X hXc, hconn Y hYc'⟩
  apply Finset.disjoint_left.mpr
  intro v hvX hvY
  rcases (hL X v).mp hvX with hx | ⟨i, hi, hx⟩ <;>
    rcases (hL Y v).mp hvY with hy | ⟨j, hj, hy⟩
  · exact Finset.disjoint_left.mp hXY hx hy
  · exact Finset.disjoint_left.mp hXY ((hMZ j v hy (hX hx)) ▸ hx) hj
  · exact Finset.disjoint_left.mp hXY hi ((hMZ i v hx (hY hy)) ▸ hy)
  · by_cases hij : i = j
    · exact Finset.disjoint_left.mp hXY hi (hij.symm ▸ hj)
    · exact Finset.disjoint_left.mp (hd i j hij) hx hy

private theorem pinnedConnectedInsert (G : Graph) (S : Finset (Fin G.n))
    (a w : Fin G.n) (ha : a ∈ S) (haw : G.graph.Adj a w)
    (hc : ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v) :
    ∀ u ∈ insert w S, ∀ v ∈ insert w S,
      Within G.graph (fun z => z ∈ insert w S) u v := by
  classical
  have anchor : ∀ u ∈ insert w S, Within G.graph (fun z => z ∈ insert w S) a u := by
    intro u hu
    rcases mem_insert.mp hu with hu | hu
    · rw [hu]
      exact .step (.refl (mem_insert_of_mem ha)) haw (mem_insert_self _ _)
    · exact (hc a ha u hu).mono (fun _ hz => mem_insert_of_mem hz)
  intro u hu v hv
  exact (anchor u hu).reverse.trans (anchor v hv)

theorem critical_six_clique_failures_pinned_transport : ∀ (G : Graph) (A B T W F : Finset (Fin G.n)) (r : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → B.Nonempty → 2 ≤ A.card → G.boundary A = T → T.card = 7 → W.card = 4 → Function.Injective r → Disjoint W ((univ : Finset (Fin 3)).image r) → T = W ∪ (univ : Finset (Fin 3)).image r → F.Nonempty → F ⊆ W → let linked := fun (U Z : Finset (Fin G.n)) (a b c d : Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ Z ∧ Y ⊆ U ∪ Z ∧ Disjoint X Y ∧ X ∩ Z = {a,b} ∧ Y ∩ Z = {c,d} ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ x ∈ F, ¬ linked A T (r 0) (r 1) (r 2) x) → ∃ (E : Finset (Fin G.n)) (s : Fin 3 → Fin G.n) (Q : Fin 3 → Finset (Fin G.n)), E ⊆ A ∧ 3 ≤ E.card ∧ (∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v) ∧ Function.Injective s ∧ Disjoint W ((univ : Finset (Fin 3)).image s) ∧ G.boundary E = W ∪ (univ : Finset (Fin 3)).image s ∧ (∀ i, r i ∈ Q i ∧ s i ∈ Q i ∧ Q i ⊆ insert (r i) A ∧ Disjoint (Q i) E ∧ Q i ∩ G.boundary E = {s i} ∧ (∀ u ∈ Q i, ∀ v ∈ Q i, Within G.graph (fun z => z ∈ Q i) u v)) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ (∀ i, 2 ≤ (E ∩ G.neighbours (s i)).card) ∧ ¬ G.graph.Adj (s 0) (s 1) ∧ (∀ x ∈ F, ¬ linked E (G.boundary E) (s 0) (s 1) (s 2) x) := by
  classical
  intro G A B T W F r hcrit hk hsep hB hA hAT hT _ hr hWr hsplit hF hFW
  dsimp only
  intro hfail
  change ∀ x ∈ F, ¬ pinnedLinked G A T (r 0) (r 1) (r 2) x at hfail
  have hWT : W ⊆ T := by
    rw [hsplit]
    exact fun _ hw => mem_union_left _ hw
  have hcardA : (G.boundary A).card = 7 := by rwa [hAT]
  have hWA : W ⊆ G.boundary A := by rwa [hAT]
  obtain ⟨E, hEA, hEcard, hcardE, hWZ, hEc, _, _, hdeg⟩ :=
    PinnedMinimalInteriorWithoutComponentBound.pinned_minimal_interior_without_component_bound
      G A B W hcrit hk hsep hB hA hcardA hWA
  let Z := G.boundary E
  obtain ⟨t, σ, M, htinj, hsinj, ht₀, hs, hM, hd, hc, _⟩ :=
    TransportPaths.transport_paths G A E hEA hcardA hcardE hk
  have ht : ∀ v, v ∈ T ↔ ∃ i, t i = v := by
    simpa only [hAT] using ht₀
  have htT (i : Fin 7) : t i ∈ T := (ht _).mpr ⟨i, rfl⟩
  have hsZ (i : Fin 7) : σ i ∈ Z := (hs _).mpr ⟨i, rfl⟩
  have hTA (v : Fin G.n) (hv : v ∈ T) : v ∉ A := by
    have hvA : v ∈ G.boundary A := by rwa [hAT]
    exact ((pinnedBoundarySpec G A v).mp hvA).1
  have hZE (v : Fin G.n) (hv : v ∈ Z) : v ∉ E :=
    ((pinnedBoundarySpec G E v).mp hv).1
  have hME (i : Fin 7) : Disjoint (M i) E := by
    apply Finset.disjoint_left.mpr
    intro v hv hvE
    rcases mem_insert.mp ((hM i).2.2 hv) with he | he
    · apply hTA _ (htT i)
      rw [← he]
      exact hEA hvE
    · exact (mem_sdiff.mp he).2 hvE
  have hMT (i : Fin 7) (v : Fin G.n) (hv : v ∈ M i) (hvT : v ∈ T) :
      v = t i := by
    rcases mem_insert.mp ((hM i).2.2 hv) with he | he
    · exact he
    · exact (hTA v hvT (mem_sdiff.mp he).1).elim
  have hMZ (i : Fin 7) (v : Fin G.n) (hv : v ∈ M i) (hvEZ : v ∈ E ∪ Z) :
      v = σ i := by
    rcases mem_union.mp hvEZ with hvE | hvZ
    · exact (Finset.disjoint_left.mp (hME i) hv hvE).elim
    · obtain ⟨j, hj⟩ := (hs v).mp hvZ
      have hvj : v ∈ M j := by
        rw [← hj]
        exact (hM j).2.1
      by_cases hij : i = j
      · simpa only [hij] using hj.symm
      · exact (Finset.disjoint_left.mp (hd i j hij) hv hvj).elim
  have hfix (i : Fin 7) (hi : t i ∈ W) : σ i = t i :=
    (hMZ i _ (hM i).1 (mem_union_right _ (hWZ hi))).symm
  have hrT (i : Fin 3) : r i ∈ T := by
    rw [hsplit]
    exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  let ρ (i : Fin 3) : Fin 7 := Classical.choose ((ht (r i)).mp (hrT i))
  have hρ (i : Fin 3) : t (ρ i) = r i :=
    Classical.choose_spec ((ht (r i)).mp (hrT i))
  have hρinj : Function.Injective ρ := by
    intro i j hij
    apply hr
    rw [← hρ i, ← hρ j, hij]
  let s (i : Fin 3) := σ (ρ i)
  have hsinj' : Function.Injective s := by
    intro i j hij
    exact hρinj (hsinj hij)
  have hsW (i : Fin 3) : s i ∉ W := by
    intro hi
    obtain ⟨j, hj⟩ := (ht (s i)).mp (hWT hi)
    have hw : t j ∈ W := by rwa [hj]
    have he : j = ρ i := hsinj ((hfix j hw).trans hj)
    have hri : r i ∈ W := by
      rw [← hρ i, ← he, hj]
      exact hi
    exact Finset.disjoint_left.mp hWr hri (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have hsZ' (i : Fin 3) : s i ∈ Z := hsZ (ρ i)
  have hsplitZ : Z = W ∪ (univ : Finset (Fin 3)).image s := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi⟩ := (hs v).mp hv
      have hit := htT i
      rw [hsplit] at hit
      rcases mem_union.mp hit with hw | hr'
      · apply mem_union_left
        rw [← hi, hfix i hw]
        exact hw
      · obtain ⟨j, _, hj⟩ := mem_image.mp hr'
        have he : i = ρ j := htinj (hj.symm.trans (hρ j).symm)
        apply mem_union_right
        refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
        change σ (ρ j) = v
        rwa [← he]
    · intro hv
      rcases mem_union.mp hv with hv | hv
      · exact hWZ hv
      · obtain ⟨i, _, hi⟩ := mem_image.mp hv
        rw [← hi]
        exact hsZ' i
  have hMsub (i : Fin 7) : M i ⊆ A ∪ T := by
    intro v hv
    rcases mem_insert.mp ((hM i).2.2 hv) with he | he
    · rw [he]
      exact mem_union_right _ (htT i)
    · exact mem_union_left _ (mem_sdiff.mp he).1
  have hEZAT : E ∪ Z ⊆ A ∪ T := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact mem_union_left _ (hEA hv)
    · obtain ⟨i, hi⟩ := (hs v).mp hv
      rw [← hi]
      exact hMsub i (hM i).2.1
  have hfailE : ∀ x ∈ F, ¬ pinnedLinked G E Z (s 0) (s 1) (s 2) x := by
    intro x hx hlink
    obtain ⟨j, hj⟩ := (ht x).mp (hWT (hFW hx))
    have hw : t j ∈ W := by
      rw [hj]
      exact hFW hx
    have hj' : σ j = x := (hfix j hw).trans hj
    have hlink' : pinnedLinked G E Z (σ (ρ 0)) (σ (ρ 1)) (σ (ρ 2)) (σ j) := by
      rw [hj']
      exact hlink
    have hl := pinnedLinkedLift G A E T Z t σ M ht hsZ hsinj
      (fun i => ⟨(hM i).1, (hM i).2.1, hMsub i⟩) hMT hMZ hd hc hEZAT
      (ρ 0) (ρ 1) (ρ 2) j hlink'
    rw [hρ 0, hρ 1, hρ 2, hj] at hl
    exact hfail x hx hl
  have hno : ¬ G.graph.Adj (s 0) (s 1) := by
    intro he
    obtain ⟨x, hx⟩ := hF
    have hxZ : x ∈ Z := hWZ (hFW hx)
    obtain ⟨p, hp, hep⟩ := ((pinnedBoundarySpec G E (s 2)).mp (hsZ' 2)).2
    obtain ⟨q, hq, heq⟩ := ((pinnedBoundarySpec G E x).mp hxZ).2
    apply hfailE x hx
    have h02 : s 0 ≠ s 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hsinj' h)
    have h12 : s 1 ≠ s 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (hsinj' h)
    have h0x : s 0 ≠ x := by
      intro h
      apply hsW 0
      rw [h]
      exact hFW hx
    have h1x : s 1 ≠ x := by
      intro h
      apply hsW 1
      rw [h]
      exact hFW hx
    have hXZ : ({s 0, s 1} : Finset (Fin G.n)) ⊆ Z := by
      intro v hv
      rcases mem_insert.mp hv with hv | hv
      · rw [hv]
        exact hsZ' 0
      · rw [mem_singleton.mp hv]
        exact hsZ' 1
    refine ⟨{s 0, s 1}, insert (s 2) (insert x E), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ hv => mem_union_right _ (hXZ hv)
    · intro v hv
      rcases mem_insert.mp hv with hv | hv
      · rw [hv]
        exact mem_union_right _ (hsZ' 2)
      · rcases mem_insert.mp hv with hv | hv
        · rw [hv]
          exact mem_union_right _ hxZ
        · exact mem_union_left _ hv
    · apply Finset.disjoint_left.mpr
      intro v hv hv'
      rcases mem_insert.mp hv with hv | hv
      · rw [hv] at hv'
        simpa [h02, h0x, hZE _ (hsZ' 0)] using hv'
      · rw [mem_singleton.mp hv] at hv'
        simpa [h12, h1x, hZE _ (hsZ' 1)] using hv'
    · ext v
      constructor
      · exact fun hv => (mem_inter.mp hv).1
      · exact fun hv => mem_inter.mpr ⟨hv, hXZ hv⟩
    · ext v
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h | h, hvZ⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact (hZE v hvZ h).elim
      · rintro (h | h)
        · exact ⟨Or.inl h, by rw [h]; exact hsZ' 2⟩
        · exact ⟨Or.inr (Or.inl h), by rw [h]; exact hxZ⟩
    · apply pinnedConnectedInsert G {s 1} (s 1) (s 0) (by simp) he.symm
      intro u hu v hv
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
      exact .refl (by simp)
    · exact pinnedConnectedInsert G (insert x E) p (s 2) (mem_insert_of_mem hp) hep
        (pinnedConnectedInsert G E q x hq heq hEc)
  refine ⟨E, s, fun i => M (ρ i), hEA, hEcard, hEc, hsinj', ?_, hsplitZ, ?_, ?_,
    fun i => hdeg _ (mem_sdiff.mpr ⟨hsZ' i, hsW i⟩), hno, hfailE⟩
  · apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, _, hi⟩ := mem_image.mp hv'
    apply hsW i
    rwa [hi]
  · intro i
    refine ⟨?_, (hM (ρ i)).2.1, ?_, hME (ρ i), ?_, hc (ρ i)⟩
    · rw [← hρ i]
      exact (hM (ρ i)).1
    · intro v hv
      rcases mem_insert.mp ((hM (ρ i)).2.2 hv) with he | he
      · exact mem_insert.mpr (Or.inl (he.trans (hρ i)))
      · exact mem_insert_of_mem (mem_sdiff.mp he).1
    · ext v
      constructor
      · intro hv
        obtain ⟨hvM, hvZ⟩ := mem_inter.mp hv
        exact mem_singleton.mpr (hMZ (ρ i) v hvM (mem_union_right _ hvZ))
      · intro hv
        rw [mem_singleton.mp hv]
        exact mem_inter.mpr ⟨(hM (ρ i)).2.1, hsZ' i⟩
  · exact fun i j hij => hd (ρ i) (ρ j) (fun he => hij (hρinj he))

end PaperFour.CriticalSixCliqueFailuresPinnedTransport

#print axioms PaperFour.CriticalSixCliqueFailuresPinnedTransport.critical_six_clique_failures_pinned_transport
