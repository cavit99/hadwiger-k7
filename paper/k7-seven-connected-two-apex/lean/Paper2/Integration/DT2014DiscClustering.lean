module

public import Paper2.Integration.MajorApices
public import Paper2.Integration.PortDrawing

@[expose] public section

namespace Paper2.Integration

open Set Surfaces

/-- Dvořák–Thomas, *List-coloring apex-minor-free graphs*,
arXiv:1401.1399v2, Lemma 30, for placed segregations. A minimum
surface deletion set prescribes the apex bags; all other bags come
from the rooted model in the linked cells. -/
theorem dt2014_30Placed : DT2014_30Placed := by
  intro U _ H s _
  obtain ⟨B,hB,hDraw⟩ := surfaceApexNumber_attained H s
  obtain ⟨D⟩ := apexPort_hasSurfaceEmbedding hDraw
  obtain ⟨r,hr,hMinor⟩ := minor_of_major_apices D
  refine ⟨r,hr,?_⟩
  intro V I _ _ G A S ordinary P τ d hm hOrder hNo
  let major := {x ∈ A | IsMajorApex S ordinary (fun i j => d (P.repr i) (P.repr j))
    r (2 * edgeCount H) x}
  change major.ncard ≤ surfaceApexNumber H s - 1
  by_contra! h
  have hCard : B.ncard ≤ major.ncard := by omega
  let : Fintype B := Fintype.ofFinite B
  let : Fintype major := Fintype.ofFinite major
  have hCard' : Fintype.card B ≤ Fintype.card major := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hCard
  let f : B ↪ major := (Fintype.equivFin B).toEmbedding.trans
    ((Fin.castLEEmb hCard').trans (Fintype.equivFin major).symm.toEmbedding)
  let inc : major ↪ A := ⟨fun x => ⟨x.val,x.property.1⟩,
    fun _ _ he => Subtype.ext (congrArg (fun y : A => y.val) he)⟩
  exact hNo (hMinor P τ d hm hOrder (f.trans inc) (fun x => (f x).property.2))

/-- The placed form of Dvořák–Thomas, arXiv:1401.1399v2, Lemma 32. -/
theorem dt2014_32Statement : DT2014_32Statement :=
  dt2014_32_of_major_bound surfaceKind_closed surfaceKind_connected dt2014_30Placed

end Paper2.Integration
