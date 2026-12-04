module

public import Paper2.HighTangle.AnnulusObstruction
public import Paper2.HighTangle.Combing
public import Paper2.HighTangle.Fans
public import Paper2.HighTangle.LowContact
public import Paper2.HighTangle.RootedPlanting
public import Paper2.HighTangle.Society
public import Paper2.OrdinaryPinwheel
public import Paper2.HighTangle.Threshold
public import Paper2.HighTangle.ZoneClearing

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor SimpleGraph Set

/-- The graph obtained by deleting the pockets and completing their
external neighbourhoods to cliques. -/
def pocketCompletion {V I : Type} (G : SimpleGraph V) (D : I → Set V) :
    SimpleGraph ↥(⋃ i, D i)ᶜ where
  Adj u v := u ≠ v ∧ (G.Adj u.val v.val ∨ ∃ i, u.val ∈ boundary G (D i) ∧ v.val ∈ boundary G (D i))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun h => Or.inl h.symm)
    (fun ⟨i, hu, hv⟩ => Or.inr ⟨i, hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The part of Yu's (2.4) used to reduce the annular-cross problem.
The paper uses the planarity of the completion. -/
def Yu2003_2_4 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (x : Fin 4 ↪ V),
    (¬ ∃ (P : G.Walk (x 0) (x 2)) (Q : G.Walk (x 1) (x 3)),
      P.IsPath ∧ Q.IsPath ∧ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support}) →
    ∃ (m : ℕ) (D : Fin m → Set V),
      (∀ i, Disjoint (D i) (range x)) ∧
      (∀ i, (boundary G (D i)).ncard ≤ 3) ∧
      Pairwise (fun i j => Disjoint (D i) (D j) ∧ Disjoint (boundary G (D i)) (D j)) ∧
      IsPlanar (pocketCompletion G D)

/-- The disc bound of DeVos–Seymour in the rural-society form of
Kawarabayashi–Norine–Thomas–Wollan, Theorem 2.5. Multiplication by twelve
expresses the rational bound without rounding. -/
def DS2003_disc : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V}
    (d : HP25.PlaneEmbedding G univ) (Y : Set V),
    d.U ⊆ Metric.closedBall (0 : ℂ) 1 →
    (∀ y ∈ Y, d.pt y ∈ Metric.sphere (0 : ℂ) 1) →
    (∀ v ∉ Y, 6 ≤ degree G v) →
    12 * order V ≤ Y.ncard ^ 2 + 6 * Y.ncard + 12

/-- Fabila-Monroy–Wood, Theorem 9, in the plane embedding of the torso. -/
def FMW2013_9 : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V}
    (d : HP25.PlaneEmbedding G univ) (x : Fin 4 ↪ V), IsKConnected 3 G →
    (∃ M : MinorModel (clique 4) G, ∀ i, x i ∈ M.bag i) ∨
    (∃ f ∈ d.faces, ∀ i, d.pt (x i) ∈ frontier f)

/-- Kawarabayashi–Wollan, Theorem 1, for disjoint source and target
sets. Equivalence preserves the endpoint paired with each source. -/
def KW2010_unique_linkage : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ width : ℕ,
    ∀ {V : Type} [Finite V] {G : SimpleGraph V} {X Y : Set V} (P : SourceLinkage G X Y),
      Disjoint X Y → X.ncard = k →
      Function.Bijective (fun x : X => (⟨P.finish x, P.finish_mem x⟩ : Y)) →
      (⋃ x : X, {v | v ∈ (P.walk x).support}) = univ →
      (∀ Q : SourceLinkage G X Y, Q.finish = P.finish →
        (⋃ x : X, {v | v ∈ (Q.walk x).support}) = univ) →
      Treewidth G ≤ width

/-- Published inputs represented by the checked modules in this branch. -/
structure HighTangleExternalInputs (D : ArrangementProjection) : Prop where
  DT2014 : DT2014_28_projection D
  /-- Dvořák–Thomas, Theorem 27, for minors rooted at vertices
  separated in the metric of the respectful tangle. -/
  DT2014_rooted : DT2014_27
  /-- Dvořák–Thomas, Lemma 26, far edges in the respectful metric. -/
  DT2014_far : DT2014_far_edge
  /-- Dvořák–Thomas, Lemma 33, construction of zones. -/
  DT2014_zones : DT2014_zone
  /-- Dvořák–Thomas, Lemma 34, clearing a zone. -/
  DT2014_clearing : DT2014_clear
  /-- Kawarabayashi–Norin–Thomas–Wollan, Theorem 1.8. -/
  KNTWlarge : KNTWlarge_1_8
  /-- Kawarabayashi–Norin–Thomas–Wollan, Theorems 11.1 and 11.2. -/
  KNTWlarge_minor : KNTWlarge_11_1_11_2
  /-- Golovach–Stamoulis–Thilikos, Corollary 1 with middle belt width five. -/
  GST2022 : GST2022_middleFive
  LT2019 : LT2019_3_5
  NT2016 : OrdinaryPinwheel.NT2016_10_2
  DKW2012 : DKW2012_5_1
  KW2010 : KW2010_unique_linkage
  Yu2003 : Yu2003_2_4
  DS2003 : DS2003_disc
  FMW2013 : FMW2013_9
  Euler : ∀ {V : Type} [Finite V] (G : SimpleGraph V), 3 ≤ order V → IsPlanar G →
    edgeCount G ≤ 3 * order V - 6 ∧ (edgeCount G = 3 * order V - 6 ↔ IsTriangulation G)
  Wagner1937 : ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → ¬ IsMinor (clique 5) G

end Paper2.HighTangle
