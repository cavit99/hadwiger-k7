import SevenColour.LinkTest

/-! From a labelled nine-vertex link to the assertions used on the ambient graph. -/
namespace SevenColour
open C21 C21.Graph
variable {G : Graph} {u : Fin G.n} {m : ℕ}

structure Realises (G : Graph) (u : Fin G.n) (m : ℕ) where
  label : Label ↪ Fin G.n
  onto : ∀ x, G.graph.Adj u x ↔ ∃ i, label i = x
  adj : ∀ i j, G.graph.Adj (label i) (label j) ↔ Arc m i j

namespace Realises
variable (L : Realises G u m)

theorem at_root (i : Label) : G.graph.Adj u (L.label i) :=
  (L.onto _).mpr ⟨i,rfl⟩

theorem common_row (b : Label) :
    common G u (L.label b) = (row m b).image L.label := by
  ext x
  simp only [common,Finset.mem_inter,mem_neighbours,Finset.mem_image,row,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hx,hb⟩
    obtain ⟨i,rfl⟩ := (L.onto x).mp hx
    exact ⟨i,(L.adj b i).mp hb,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨L.at_root i,(L.adj _ _).mpr hi⟩

theorem count (b : Label) : (common G u (L.label b)).card = (row m b).card := by
  rw [L.common_row,Finset.card_image_of_injective _ L.label.injective]

theorem outside {b v c x : Label} (h : Other b v c x) :
    Outside G u (L.label b) (L.label v) (L.label c) (L.label x) :=
  ⟨L.at_root x,L.label.injective.ne h.1,L.label.injective.ne h.2.1,
    L.label.injective.ne h.2.2⟩

theorem eligible {b : Label} (t : Test m b) : Eligible G u (L.label b) := by
  refine ⟨⟨L.at_root b,(L.count b).trans t.1⟩,?_⟩
  intro v c vc h
  have hv : v ∈ common G u (L.label b) := by rw [h]; simp
  have hc : c ∈ common G u (L.label b) := by rw [h]; simp
  obtain ⟨i,rfl⟩ := (L.onto v).mp ((G.mem_neighbours _ _).mp (Finset.mem_inter.mp hv).1)
  obtain ⟨j,rfl⟩ := (L.onto c).mp ((G.mem_neighbours _ _).mp (Finset.mem_inter.mp hc).1)
  have tested := t.2 i j (fun eq => vc (congrArg L.label eq))
    ((L.adj b i).mp ((G.mem_neighbours _ _).mp (Finset.mem_inter.mp hv).2))
    ((L.adj b j).mp ((G.mem_neighbours _ _).mp (Finset.mem_inter.mp hc).2))
  refine ⟨(L.adj i j).mpr tested.1,?_⟩
  intro high
  rw [L.count] at high
  obtain ⟨⟨d,a,hd,ha,id',ia,da,nda⟩,⟨k,l,hk,hl,ik,jk,il,jl,kl,nkl⟩⟩ := tested.2 high
  exact ⟨⟨L.label d,L.label a,L.outside hd,L.outside ha,
      (L.adj _ _).mpr id',mt (L.adj _ _).mp ia,L.label.injective.ne da,mt (L.adj _ _).mp nda⟩,
    ⟨L.label k,L.label l,L.outside hk,L.outside hl,mt (L.adj _ _).mp ik,
      mt (L.adj _ _).mp jk,mt (L.adj _ _).mp il,mt (L.adj _ _).mp jl,
      L.label.injective.ne kl,mt (L.adj _ _).mp nkl⟩⟩

end Realises

end SevenColour
