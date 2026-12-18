import PaperFour.Cuts
import PaperFour.AllGlue
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.ThreeCutSplitContradiction
open C21 C21.Graph Finset
open scoped Classical
private theorem split_mem_boundary (G : Graph) (A : Finset (Fin G.n)) (v : Fin G.n) :
    v ∈ G.boundary A ↔ v ∉ A ∧ ∃ w ∈ A, G.graph.Adj w v := by
  classical
  first
  | exact G.mem_boundary A v
  | exact mem_vertexBoundary G.graph A v
  | simpa only [and_comm, SimpleGraph.adj_comm] using (G.mem_boundary A v)
  | exact?
  | simp [C21.Graph.boundary, C21.Graph.mem_neighbours, Finset.Nonempty,
      SimpleGraph.adj_comm, and_comm, and_left_comm, and_assoc]

private theorem split_full_boundary (G : Graph) (T : Finset (Fin G.n))
    (hc : KConnected 7 G) (hT : T.card = 7) {a b : Fin G.n}
    (ha : a ∉ T) (hb : b ∉ T)
    (hab : ¬ Within G.graph (fun z => z ∉ T) a b) :
    ∀ x ∉ T, ∃ D : Finset (Fin G.n),
      (∀ z, z ∈ D ↔ Within G.graph (fun v => v ∉ T) x z) ∧
      G.boundary D = T := by
  classical
  let A := Finset.univ.filter (fun v : Fin G.n =>
    Within G.graph (fun z => z ∉ T) a v)
  have hA (v : Fin G.n) : v ∈ A ↔ Within G.graph (fun z => z ∉ T) a v := by
    simp [A]
  have hcut : Cut G T := by
    refine ⟨A, ⟨a, (hA a).2 (.refl ha)⟩, Finset.disjoint_left.mpr ?_, ?_,
      ⟨b, fun h => hab ((hA b).1 h), hb⟩⟩
    · intro v hv ht
      exact ((hA v).1 hv).finish ht
    · intro v hv
      by_contra hvt
      obtain ⟨hn, w, hw, e⟩ := (split_mem_boundary G A v).1 hv
      exact hn ((hA v).2 (.step ((hA w).1 hw) e hvt))
  have hmin : ∀ S ⊂ T, ¬ Cut G S := by
    intro S hST hS
    obtain ⟨D, hD, _, hDS, v, hvD, hvS⟩ := hS
    have hsep : G.Separated D {v} := by
      change Disjoint D ({v} : Finset (Fin G.n)) ∧
        ∀ x ∈ D, ∀ y ∈ ({v} : Finset (Fin G.n)), ¬ G.graph.Adj x y
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro x hx hxv
        have he : x = v := Finset.mem_singleton.mp hxv
        exact hvD (he ▸ hx)
      · intro x hx y hyv e
        have he : y = v := Finset.mem_singleton.mp hyv
        rw [he] at e
        exact hvS (hDS ((split_mem_boundary G D v).2 ⟨hvD, x, hx, e⟩))
    have hge := hc.2 D {v} hD (by simp) hsep
    have hle := Finset.card_le_card hDS
    have hlt := Finset.card_lt_card hST
    omega
  exact Cuts.full_boundary G T hcut hmin

private theorem split_block_connected (G : Graph) (T A S : Finset (Fin G.n))
    {x : Fin G.n}
    (hA : ∀ v, v ∈ A ↔ Within G.graph (fun z => z ∉ T) x v)
    (hbd : G.boundary A = T) (hS : S ⊆ T) :
    ∀ u ∈ A ∪ S, ∀ v ∈ A ∪ S,
      Within G.graph (fun z => z ∈ A ∪ S) u v := by
  have hpath (u v : Fin G.n) (p : Within G.graph (fun z => z ∉ T) u v) :
      Within G.graph (fun z => z ∉ T) x u →
        Within G.graph (fun z => z ∈ A ∪ S) x u →
        Within G.graph (fun z => z ∈ A ∪ S) x v := by
    induction p with
    | refl _ => exact fun _ q => q
    | step p e hz ih =>
      intro q r
      exact .step (ih q r) e
        (Finset.mem_union_left _ ((hA _).2 (.step (q.trans p) e hz)))
  have hreach (v : Fin G.n) (hv : v ∈ A ∪ S) :
      Within G.graph (fun z => z ∈ A ∪ S) x v := by
    rcases Finset.mem_union.mp hv with hvA | hvS
    · have p := (hA v).1 hvA
      have q : Within G.graph (fun z => z ∉ T) x x := .refl p.start
      exact hpath x v p q (.refl (Finset.mem_union_left _ ((hA x).2 q)))
    · have hvbd : v ∈ G.boundary A := by rw [hbd]; exact hS hvS
      obtain ⟨_, w, hw, e⟩ := (split_mem_boundary G A v).1 hvbd
      have p := (hA w).1 hw
      have q : Within G.graph (fun z => z ∉ T) x x := .refl p.start
      exact .step (hpath x w p q (.refl (Finset.mem_union_left _ ((hA x).2 q)))) e hv
  intro u hu v hv
  exact (hreach u hu).reverse.trans (hreach v hv)
theorem three_cut_split_contradiction : ∀ (G : Graph) (T U P K : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → U ∪ P ∪ K = T → Disjoint U P → Disjoint U K → Disjoint P K → U.card = 3 → P.Nonempty → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.graph.Adj x y) → False := by
  classical
  intro G T U P K a b c hcrit hc hT ha hb hcc hab hac hbc hsplit hUP _ _
    hUcard hP hUi hPi hK
  have hfull := split_full_boundary G T hc hT ha hb hab
  have hpart (v : Fin G.n) : v ∈ T ↔ v ∈ U ∨ v ∈ P ∨ v ∈ K := by
    rw [← hsplit]
    simp only [Finset.mem_union, or_assoc]
  have hUT : U ⊆ T := by
    intro v hv
    exact (hpart v).2 (Or.inl hv)
  have hPT : P ⊆ T := by
    intro v hv
    exact (hpart v).2 (Or.inr (Or.inl hv))
  let E (u v : Fin G.n) : Prop :=
    u = v ∨ (u ∈ U ∧ v ∈ U) ∨ (u ∈ P ∧ v ∈ P)
  have hretain (d x y : Fin G.n) (hd : d ∉ T) (hx : x ∉ T) (hy : y ∉ T)
      (hxd : ¬ Within G.graph (fun z => z ∉ T) x d)
      (hyd : ¬ Within G.graph (fun z => z ∉ T) y d)
      (hxy : ¬ Within G.graph (fun z => z ∉ T) x y) :
      ∃ f : Fin G.n → Fin 6,
        (∀ u, u ∈ T ∨ Within G.graph (fun z => z ∉ T) d u →
          ∀ v, v ∈ T ∨ Within G.graph (fun z => z ∉ T) d v →
            G.graph.Adj u v → f u ≠ f v) ∧
        ∀ u ∈ T, ∀ v ∈ T, f u = f v ↔ E u v := by
    obtain ⟨B, hB, _⟩ := hfull d hd
    obtain ⟨A₁, h₁, hb₁⟩ := hfull x hx
    obtain ⟨A₂, h₂, hb₂⟩ := hfull y hy
    have ho₁ (v : Fin G.n) (hv : v ∈ A₁) : v ∉ T := ((h₁ v).1 hv).finish
    have ho₂ (v : Fin G.n) (hv : v ∈ A₂) : v ∉ T := ((h₂ v).1 hv).finish
    let X := A₁ ∪ U
    let Y := A₂ ∪ P
    have hdis : Disjoint (A₁ ∪ A₂) (B ∪ T) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hw with hw | hw
        · exact hxd (((h₁ v).1 hv).trans ((hB v).1 hw).reverse)
        · exact ho₁ v hv hw
      · rcases Finset.mem_union.mp hw with hw | hw
        · exact hyd (((h₂ v).1 hv).trans ((hB v).1 hw).reverse)
        · exact ho₂ v hv hw
    have hX : X ⊆ (A₁ ∪ A₂) ∪ T := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
      · exact Finset.mem_union_right _ (hUT hv)
    have hY : Y ⊆ (A₁ ∪ A₂) ∪ T := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
      · exact Finset.mem_union_right _ (hPT hv)
    have hXY : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases Finset.mem_union.mp hw with hw | hw
        · exact hxy (((h₁ v).1 hv).trans ((h₂ v).1 hw).reverse)
        · exact ho₁ v hv (hPT hw)
      · rcases Finset.mem_union.mp hw with hw | hw
        · exact ho₂ v hw (hUT hv)
        · exact (Finset.disjoint_left.mp hUP) hv hw
    have hUX : U ⊆ X := by
      intro v hv
      exact Finset.mem_union_right _ hv
    have hXcard : 2 ≤ X.card := by
      have hle := Finset.card_le_card hUX
      omega
    obtain ⟨p, hp⟩ := hP
    have hYn : Y.Nonempty := ⟨p, Finset.mem_union_right _ hp⟩
    have hinter (A S : Finset (Fin G.n)) (ho : ∀ v ∈ A, v ∉ T) (hs : S ⊆ T) :
        (A ∪ S) ∩ T = S := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hv | hv, ht⟩
        · exact (ho v hv ht).elim
        · exact hv
      · exact fun hv => ⟨Or.inr hv, hs hv⟩
    have hXT : X ∩ T = U := hinter A₁ U ho₁ hUT
    have hYT : Y ∩ T = P := hinter A₂ P ho₂ hPT
    obtain ⟨f, hf, hfblock⟩ :=
      TwoBlockRetainedColour.two_block_retained_colour G T (A₁ ∪ A₂) B X Y
        hcrit hdis hX hY hXY hXcard hYn (by
          intro W hW
          have he : W = X ∨ W = Y := by simpa using hW
          rcases he with he | he
          · rw [he]
            exact ⟨split_block_connected G T A₁ U h₁ hb₁ hUT,
              by simpa only [hXT] using hUi⟩
          · rw [he]
            exact ⟨split_block_connected G T A₂ P h₂ hb₂ hPT,
              by simpa only [hYT] using hPi⟩)
    have hclass (A S W : Finset (Fin G.n)) (hw : W ∈ [X, Y])
        (hw' : W = A ∪ S) (hwt : W ∩ T = S) (ho : ∀ v ∈ A, v ∉ T)
        (hbd : G.boundary A = T) :
        ∀ u ∈ S, (∀ v ∈ S, f u = f v) ∧ ∀ z ∈ T, z ∉ S → f u ≠ f z := by
      intro u hu
      obtain ⟨heq, hne⟩ := hfblock W hw u (by rw [hwt]; exact hu)
      refine ⟨fun v hv => heq v (by rw [hwt]; exact hv), ?_⟩
      intro z hz hzs
      apply hne z (Finset.mem_union_right _ hz)
      · rw [hw']
        exact fun hm => (Finset.mem_union.mp hm).elim (fun hzA => ho z hzA hz) hzs
      · have hzbd : z ∈ G.boundary A := by rw [hbd]; exact hz
        obtain ⟨_, w, hwA, e⟩ := (split_mem_boundary G A z).1 hzbd
        exact ⟨w, by rw [hw']; exact Finset.mem_union_left _ hwA, e⟩
    have hfU := hclass A₁ U X (by simp) rfl hXT ho₁ hb₁
    have hfP := hclass A₂ P Y (by simp) rfl hYT ho₂ hb₂
    have hmem (v : Fin G.n) (hv : v ∈ T ∨ Within G.graph (fun z => z ∉ T) d v) :
        v ∈ B ∪ T :=
      hv.elim (Finset.mem_union_right _) (fun p => Finset.mem_union_left _ ((hB v).2 p))
    refine ⟨f, fun u hu v hv e => hf u (hmem u hu) v (hmem v hv) e, ?_⟩
    intro u hu v hv
    change f u = f v ↔ u = v ∨ (u ∈ U ∧ v ∈ U) ∨ (u ∈ P ∧ v ∈ P)
    constructor
    · intro he
      by_cases huU : u ∈ U
      · have hvU : v ∈ U := by
          by_contra hn
          exact (hfU u huU).2 v hv hn he
        exact Or.inr (Or.inl ⟨huU, hvU⟩)
      by_cases huP : u ∈ P
      · have hvP : v ∈ P := by
          by_contra hn
          exact (hfP u huP).2 v hv hn he
        exact Or.inr (Or.inr ⟨huP, hvP⟩)
      have hvU : v ∉ U := fun h => (hfU v h).2 u hu huU he.symm
      have hvP : v ∉ P := fun h => (hfP v h).2 u hu huP he.symm
      have huK := (((hpart u).1 hu).resolve_left huU).resolve_left huP
      have hvK := (((hpart v).1 hv).resolve_left hvU).resolve_left hvP
      refine Or.inl ?_
      by_contra hn
      exact hf u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)
        (hK u huK v hvK hn) he
    · rintro (h | ⟨huU, hvU⟩ | ⟨huP, hvP⟩)
      · exact congrArg f h
      · exact (hfU u huU).1 v hvU
      · exact (hfP u huP).1 v hvP
  have hall (d : Fin G.n) (hd : d ∉ T) :
      ∃ f : Fin G.n → Fin 6,
        (∀ u, u ∈ T ∨ Within G.graph (fun z => z ∉ T) d u →
          ∀ v, v ∈ T ∨ Within G.graph (fun z => z ∉ T) d v →
            G.graph.Adj u v → f u ≠ f v) ∧
        ∀ u ∈ T, ∀ v ∈ T, f u = f v ↔ E u v := by
    by_cases had : Within G.graph (fun z => z ∉ T) a d
    · exact hretain d b c hd hb hcc (fun p => hab (had.trans p.reverse))
        (fun p => hac (had.trans p.reverse)) hbc
    · by_cases hbd : Within G.graph (fun z => z ∉ T) b d
      · exact hretain d a c hd ha hcc had (fun p => hbc (hbd.trans p.reverse)) hac
      · exact hretain d a b hd ha hb had hbd hab
  obtain ⟨g, hg, hgE⟩ := hall a ha
  have hcolor : G.graph.Colorable 6 := by
    apply AllGlue.component_glue G T g
    · intro u hu v hv e
      exact hg u (Or.inl hu) v (Or.inl hv) e
    · intro d hd
      obtain ⟨f, hf, hfE⟩ := hall d hd
      exact ⟨f, hf, fun u hu v hv => (hfE u hu v hv).trans (hgE u hu v hv).symm⟩
  have hncolor : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.not_colorable
    | exact hcrit.notColorable
    | unfold SevenColour.CriticalAt at hcrit
      tauto
    | exact?
  exact hncolor hcolor

end PaperFour.ThreeCutSplitContradiction

#print axioms PaperFour.ThreeCutSplitContradiction.three_cut_split_contradiction
