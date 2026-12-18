import Section6Pilot.StableEndSplits
import PaperFour.Bundle

namespace Section6Pilot.StableEnd
open C21 C21.Graph Finset
open scoped Classical
variable {G : Graph} {A B T U R : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f e : Fin G.n → Fin 6}

private theorem three (U : Finset (Fin G.n)) (hc : U.card = 3)
    (a b c : Fin G.n) (ha : a ∈ U) (hb : b ∈ U) (hc' : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : U = {a,b,c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  · rw [hc,card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]

theorem finish (h : Frame G A B T U p q z t f e)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hr : R ∩ T = {p,q}) (hR : R ⊆ A ∪ T) (rc : Conn G R)
    (hcol : ∀ r ∈ R, f r = 1 ∨ f r = 4)
    (h5 : Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 1 ∨ f w = 5)) p q) :
    Result G A B T U p q z t := by
  classical
  let W : Finset (Fin G.n) := {p,q,z,t}
  let N := (A ∪ T) \ (R ∪ {z,t})
  let C := cells G N
  obtain ⟨b,hb,hpq,hzt,hdiff,hflat,_,hmode⟩ := contract h hR hr rc
  have same (x) (hx : x ∈ U) (y) (hy : y ∈ U) (hc : C x = C y) : b x = b y := by
    have hm : y ∈ C y := mem_filter.mpr ⟨outside h hr hy,.refl (outside h hr hy)⟩
    rw [← hc] at hm
    exact hflat x y (mem_filter.mp hm).2
  by_cases hz : b p = b z
  · have exactB : ExactEnd G B T U p q z t b :=
      ⟨hb,hpq,hz, fun he => hzt (hz.symm.trans he),hdiff⟩
    by_cases hi : Set.InjOn C (↑U : Set (Fin G.n))
    · rcases separated h hr hR rc hcol h5 hi with res|all
      · exact res
      exact ⟨b,exactB,Or.inr (Or.inr all)⟩
    by_cases hm : ∀ u ∈ U, ∀ v ∈ U, b u = b v
    · have hUT : U ⊆ T := by rw [h.split]; exact subset_union_left
      have ht : t ∈ T \ U := by
        refine mem_sdiff.mpr ⟨by rw [h.split]; simp,fun hn => disjoint_left.mp h.dis hn (by simp)⟩
      obtain ⟨x,hx,htx⟩ := PaperFour.TripleDominate.triple_dominates G T alpha U hUT
        h.card (fun a ha y hy _ hadj => h.orig a (h.sub.1 ha) y (h.sub.1 hy) hadj
          ((h.zero a ha).trans (h.zero y hy).symm)) t ht
      refine ⟨b,exactB,Or.inl ⟨hm,?_⟩⟩
      intro u hu he
      exact hb t (mem_union_right _ (mem_sdiff.mp ht).1) x (mem_union_right _ (hUT hx))
        htx (he.symm.trans (hm u hu x hx))
    have pair : ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ C u = C v := by
      by_contra hn
      exact hi (fun u hu v hv he => Classical.byContradiction
        (fun hne => hn ⟨u,hu,v,hv,hne,he⟩))
    obtain ⟨u,hu,v,hv,huv,hc⟩ := pair
    have he := same u hu v hv hc
    apply pairResult h exactB hu hv huv he
    intro d hd hdu hdv
    have cover := three U h.card u v d hu hv hd huv hdu.symm hdv.symm
    have hn : b d ≠ b v := by
      intro eq
      apply hm
      have all (x) (hx : x ∈ U) : b x = b v := by
        rw [cover] at hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> simp [he,eq]
      exact fun x hx y hy => (all x hx).trans (all y hy).symm
    have test (x) (hx : x ∈ U) : x = d ↔ b x = b d := by
      rw [cover] at hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> simp [he,Ne.symm hn,Ne.symm hdu,Ne.symm hdv]
    apply singles h hr hR hcol d
    intro x hx y hy hxy
    simp only [single,test x hx,test y hy,same x hx y hy hxy]
  obtain ⟨g,_,gp,gq,gz,mode,part,large⟩ := hmode hz
  obtain ⟨bi,bd⟩ := large hcol
  have hi : Set.InjOn C (↑U : Set (Fin G.n)) := fun x hx y hy he =>
    bi hx hy (same x hx y hy he)
  rcases separated h hr hR rc hcol h5 hi with res|all
  · exact res
  obtain ⟨a,d,ha,hd,ap,aq,az,at',dp,dq,dz,dt,hU,hpart⟩ := all b
  have pick : ∃ c, Good G (A ∪ T) c ∧ (∀ x ∈ W, c x = g x) ∧ ∀ u ∈ U, c u = a u := by
    rcases mode with m|m
    · refine ⟨a,ha,?_,fun _ _ => rfl⟩
      intro w hw
      simp only [W,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> simp [m,ap,aq,az,at',h.fp,h.fq,h.fz,h.ft]
    · refine ⟨d,hd,?_,fun u hu => (hU u hu).2⟩
      intro w hw
      simp only [W,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl <;> simp [m,dp,dq,dz,dt,h.ep,h.eq',h.ez,h.et]
  obtain ⟨c,hc,cw,cu⟩ := pick
  have cross (x) (hx : x ∈ U) (y) (hy : y ∈ W) : c x ≠ c y ∧ b x ≠ b y := by
    refine ⟨?_,fun he => disjoint_left.mp bd (mem_image_of_mem b hx)
      (he.symm ▸ mem_image_of_mem b hy)⟩
    rw [cu x hx,cw y hy]
    intro he
    apply (hU x hx).1
    rw [he]
    have gt : g t = 1 ∨ g t = 3 := by
      rcases mode with m|m
      · exact Or.inr ((congrFun m _).trans h.ft)
      · exact Or.inl ((congrFun m _).trans h.et)
    simp only [W,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [gp,gq,gz]
    exact gt.imp_right Or.inr
  exfalso
  apply clash h hc hb
  intro x hx y hy
  rw [h.split,mem_union] at hx hy
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · rw [cu x hx,cu y hy]; exact hpart x hx y hy
  · exact iff_of_false (cross x hx y hy).1 (cross x hx y hy).2
  · exact iff_of_false (cross y hy x hx).1.symm (cross y hy x hx).2.symm
  · rw [cw x hx,cw y hy]; exact (part x hx y hy).symm

#print axioms finish
end Section6Pilot.StableEnd
