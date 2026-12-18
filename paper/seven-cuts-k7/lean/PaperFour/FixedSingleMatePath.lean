import PaperFour

namespace PaperFour.FixedSingleMatePath
open C21 C21.Graph Finset
open scoped Classical
theorem fixed_single_mate_path : ∀ (G : Graph) (T A : Finset (Fin G.n)) (u v a b : Fin G.n) (f : Fin G.n → Fin 6), [u,v,a,b].Nodup → ({u,v,a,b} : Finset (Fin G.n)) ⊆ T → Disjoint A T → let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x,y} : Finset (Fin G.n)) ∈ m)); exactOn {{u,v}} f → (¬ ∃ g : Fin G.n → Fin 6, exactOn {{u,v},{a,b}} g) → Within G.graph (fun x => x ∈ A ∪ T ∧ (f x = f a ∨ f x = f b)) a b := by
  classical
  intro G T A u v a b f hnd hsub _
  dsimp only
  intro hf hno
  have hu : u ∉ [v,a,b] := (List.nodup_cons.mp hnd).1
  have hv : v ∉ [a,b] := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
  have ha : a ∉ [b] :=
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1
  have hab : a ≠ b := by simpa using ha
  have haUV : a ∉ ({u,v} : Finset (Fin G.n)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with e | e
    · exact hu (by simp [e])
    · have e' : a = v := Finset.mem_singleton.mp e
      exact hv (by simp [e'])
  have hbUV : b ∉ ({u,v} : Finset (Fin G.n)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with e | e
    · exact hu (by simp [e])
    · have e' : b = v := Finset.mem_singleton.mp e
      exact hv (by simp [e'])
  have haT : a ∈ T := hsub (by simp)
  have hbT : b ∈ T := hsub (by simp)
  have uniqueColour {w x : Fin G.n} (hw : w ∈ T)
      (hwUV : w ∉ ({u,v} : Finset (Fin G.n))) (hx : x ∈ T)
      (he : f x = f w) : x = w := by
    by_contra hne
    have hp : ({x,w} : Finset (Fin G.n)) = {u,v} :=
      Finset.mem_singleton.mp ((hf.2 x hx w hw hne).mp he)
    apply hwUV
    rw [← hp]
    simp
  have hcol : f a ≠ f b := fun he => hab (uniqueColour hbT hbUV haT he)
  let P : Fin G.n → Prop := fun x =>
    Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f a ∨ f z = f b)) a x
  by_contra hnb
  have hbP : ¬ P b := hnb
  have haP : P a := Within.refl ⟨Finset.mem_union.mpr (Or.inr haT), Or.inl rfl⟩
  have inColours {x : Fin G.n} (hx : P x) : f x = f a ∨ f x = f b := by
    change Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f a ∨ f z = f b)) a x at hx
    exact hx.finish.2
  have onlyA {x : Fin G.n} (hxT : x ∈ T) (hx : P x) : x = a := by
    rcases inColours hx with he | he
    · exact uniqueColour haT haUV hxT he
    · have hxb : x = b := uniqueColour hbT hbUV hxT he
      rw [hxb] at hx
      exact (hbP hx).elim
  let s : Fin 6 → Fin 6 := fun c =>
    if c = f a then f b else if c = f b then f a else c
  have sa : s (f a) = f b := by simp [s]
  have sb : s (f b) = f a := by simp [s, Ne.symm hcol]
  have sinv (c : Fin 6) : s (s c) = c := by
    by_cases hca : c = f a
    · rw [hca, sa, sb]
    by_cases hcb : c = f b
    · rw [hcb, sb, sa]
    have hc : s c = c := by simp [s, hca, hcb]
    simp only [hc]
  let g : Fin G.n → Fin 6 := fun x => if P x then s (f x) else f x
  have gIn {x : Fin G.n} (hx : P x) : g x = s (f x) := by simp [g, hx]
  have gOut {x : Fin G.n} (hx : ¬ P x) : g x = f x := by simp [g, hx]
  have gColours {x : Fin G.n} (hx : P x) : g x = f a ∨ g x = f b := by
    rw [gIn hx]
    rcases inColours hx with he | he
    · exact Or.inr (by rw [he, sa])
    · exact Or.inl (by rw [he, sb])
  have cross {x y : Fin G.n} (hx : P x) (hy : ¬ P y) (hyS : y ∈ A ∪ T)
      (hxy : G.graph.Adj x y) : g x ≠ g y := by
    intro he
    have hc := gColours hx
    rw [he, gOut hy] at hc
    exact hy (Within.step hx hxy ⟨hyS, hc⟩)
  have ga : g a = f b := (gIn haP).trans sa
  have gT {x : Fin G.n} (hxT : x ∈ T) (hxa : x ≠ a) : g x = f x :=
    gOut (fun hx => hxa (onlyA hxT hx))
  have newAtA (y : Fin G.n) (hy : y ∈ T) (hya : y ≠ a) :
      g a = g y ↔
        ({a,y} : Finset (Fin G.n)) ∈ ({{u,v},{a,b}} : Finset (Finset (Fin G.n))) := by
    rw [ga, gT hy hya]
    constructor
    · intro he
      have hyb : y = b := uniqueColour hbT hbUV hy he.symm
      rw [hyb]
      simp
    · intro hm
      rcases Finset.mem_insert.mp hm with he | he
      · exfalso
        apply haUV
        rw [← he]
        simp
      · have hp : ({a,y} : Finset (Fin G.n)) = {a,b} :=
          Finset.mem_singleton.mp he
        have hym : y ∈ ({a,b} : Finset (Fin G.n)) := by
          rw [← hp]
          simp
        rcases Finset.mem_insert.mp hym with e | e
        · exact (hya e).elim
        · have hyb : y = b := Finset.mem_singleton.mp e
          rw [hyb]
  apply hno
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hp : P x
    · by_cases hq : P y
      · rw [gIn hp, gIn hq]
        intro he
        apply hf.1 x hx y hy hxy
        exact (sinv (f x)).symm.trans ((congrArg s he).trans (sinv (f y)))
      · exact cross hp hq hy hxy
    · by_cases hq : P y
      · exact (cross hq hp hx hxy.symm).symm
      · rw [gOut hp, gOut hq]
        exact hf.1 x hx y hy hxy
  · intro x hx y hy hxy
    by_cases hxa : x = a
    · have hya : y ≠ a := fun he => hxy (hxa.trans he.symm)
      rw [hxa]
      exact newAtA y hy hya
    · by_cases hya : y = a
      · rw [hya]
        have hp : ({x,a} : Finset (Fin G.n)) = {a,x} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact or_comm
        rw [hp]
        exact (eq_comm : g x = g a ↔ g a = g x).trans (newAtA x hx hxa)
      · rw [gT hx hxa, gT hy hya, hf.2 x hx y hy hxy]
        constructor
        · intro hm
          exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm))
        · intro hm
          rcases Finset.mem_insert.mp hm with he | he
          · exact Finset.mem_singleton.mpr he
          · have hp : ({x,y} : Finset (Fin G.n)) = {a,b} :=
              Finset.mem_singleton.mp he
            have ham : a ∈ ({x,y} : Finset (Fin G.n)) := by
              rw [hp]
              simp
            simp [Ne.symm hxa, Ne.symm hya] at ham

end PaperFour.FixedSingleMatePath

#print axioms PaperFour.FixedSingleMatePath.fixed_single_mate_path
