module

public import Paper2.ExtLinkages.TemplatePaths
public import Paper2.ExtLinkages.JoinedDoublecrossCap
import Paper2.ExtLinkages.CapDecomposition
import GraphMinor.GM09.Section10g

/-! Trim the outer leaves from a target whose junctions are strictly in
the core. Each removed prefix gives a radial path to the resulting cap. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM09

private structure CapPiece {V E : Type} (S T : Society V E) (N : Neighborhood V E)
    (P : Graph V E) (a b : V) (la lb : Prop) where
  x : V
  y : V
  left : Graph V E
  cap : Graph V E
  right : Graph V E
  distinct : x ≠ y
  cap_path : IsGraphPathWithEnds S.G cap x y
  cap_le : cap ≤ P
  x_core : x ∈ V(T.G)
  y_core : y ∈ V(T.G)
  left_radial : la → IsFromToPathWithEnds N.G left N.Ω.bar N.Ω₀.bar a x
  right_radial : lb → IsFromToPathWithEnds N.G right N.Ω.bar N.Ω₀.bar b y
  left_le : la → left ≤ P
  right_le : lb → right ≤ P
  left_meets : la → V(left) ∩ V(cap) = {x}
  right_meets : lb → V(right) ∩ V(cap) = {y}
  left_kept : ¬ la → x = a
  right_kept : ¬ lb → y = b
  disjoint : la → lb → Disjoint V(left) V(right)

private theorem trim_cap_piece {V E : Type} {S T : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition T N) (hd : Disjoint N.Ω.bar N.Ω₀.bar)
    {P : Graph V E} {a b : V} {la lb : Prop} (hP : IsGraphPathWithEnds S.G P a b) (hab : a ≠ b)
    (ha : la → a ∈ N.Ω.bar) (hb : lb → b ∈ N.Ω.bar)
    (haT : ¬ la → a ∈ V(T.G) \ N.Ω₀.bar) (hbT : ¬ lb → b ∈ V(T.G) \ N.Ω₀.bar)
    (hclean : V(P) ∩ N.Ω.bar ⊆ {a, b}) (hout : la → lb → ¬ P ≤ N.G) :
    Nonempty (CapPiece S T N P a b la lb) := by
  classical
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  have core {q : V} (hq : q ∈ N.Ω₀.bar) : q ∈ V(T.G) :=
    (hcuff.symm ▸ hq : q ∈ V(T.G) ∩ V(N.G)).1
  have cuff {R : Graph V E} {p q : V} (hR : IsFromToPathWithEnds N.G R N.Ω.bar N.Ω₀.bar p q) :
      q ∈ N.Ω₀.bar := (hR.2.2 ▸ mem_singleton q : q ∈ V(R) ∩ N.Ω₀.bar).2
  have off {q : V} (hq : q ∈ V(T.G) \ N.Ω₀.bar) : q ∉ N.Ω.bar := fun h =>
    hq.2 (hcuff ▸ ⟨hq.1, N.bar_subset h⟩)
  by_cases hla : la <;> by_cases hlb : lb
  · have hm : V(P) ∩ S.Ω.bar = {a, b} := hcomp.2.1 ▸ (subset_antisymm hclean (by
      rintro _ (rfl | rfl)
      · exact ⟨hP.left_mem, ha hla⟩
      · exact ⟨hP.right_mem, hb hlb⟩))
    obtain ⟨A, M, B, x, y, hxy, hA, hB, hM, hAP, hMP, hBP, hdAB, hAM, hBM, _⟩ :=
      path_radial_decomposition_of_not_le hcomp hd
        ⟨hP, hab, hcomp.2.1 ▸ ha hla, hcomp.2.1 ▸ hb hlb⟩ hm (hout hla hlb)
    exact ⟨⟨x, y, A, M, B, hxy, hM, hMP, core (cuff hA), core (cuff hB), fun _ => hA, fun _ => hB,
      fun _ => hAP, fun _ => hBP, fun _ => hAM, fun _ => hBM, fun h => (h hla).elim,
      fun h => (h hlb).elim, fun _ _ => hdAB⟩⟩
  · have hclean' : V(P) ∩ N.Ω.bar ⊆ {a} := by
      rintro q ⟨hqP, hq⟩
      rcases hclean ⟨hqP, hq⟩ with rfl | rfl
      · rfl
      · exact (off (hbT hlb) hq).elim
    obtain ⟨x, A, M, hA, hM, hAP, hMP, hAM⟩ :=
      path_radial_split_to_core hcomp hd hP (ha hla) (hbT hlb).1 hclean'
    have hx := cuff hA
    exact ⟨⟨x, b, A, M, ⊥, fun h => (hbT hlb).2 (h ▸ hx), hM, hMP, core hx, (hbT hlb).1,
      fun _ => hA, fun h => (hlb h).elim, fun _ => hAP, fun h => (hlb h).elim,
      fun _ => hAM, fun h => (hlb h).elim, fun h => (h hla).elim, fun _ => rfl,
      fun _ h => (hlb h).elim⟩⟩
  · have hclean' : V(P) ∩ N.Ω.bar ⊆ {b} := by
      rintro q ⟨hqP, hq⟩
      rcases hclean ⟨hqP, hq⟩ with rfl | rfl
      · exact (off (haT hla) hq).elim
      · rfl
    obtain ⟨y, B, M, hB, hM, hBP, hMP, hBM⟩ :=
      path_radial_split_to_core hcomp hd hP.symm (hb hlb) (haT hla).1 hclean'
    have hy := cuff hB
    exact ⟨⟨a, y, ⊥, M, B, fun h => (haT hla).2 (h.symm ▸ hy), hM.symm, hMP, (haT hla).1, core hy,
      fun h => (hla h).elim, fun _ => hB, fun h => (hla h).elim, fun _ => hBP,
      fun h => (hla h).elim, fun _ => hBM, fun _ => rfl, fun h => (h hlb).elim,
      fun h _ => (hla h).elim⟩⟩
  · exact ⟨⟨a, b, ⊥, P, ⊥, hab, hP, le_rfl, (haT hla).1, (hbT hlb).1,
      fun h => (hla h).elim, fun h => (hlb h).elim, fun h => (hla h).elim,
      fun h => (hlb h).elim, fun h => (hla h).elim, fun h => (hlb h).elim,
      fun _ => rfl, fun _ => rfl, fun h _ => (hla h).elim⟩⟩

/-- A target meeting the outer cuff precisely at its marked leaves and
having clean returns gives a subdivided cap on those leaves' radial
feet. Each edge between two leaves must enter the core. -/
theorem cap_and_radials_of_target_in_core {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} (hcomp : S.IsComposition T N) {D : Presentation N}
    (hclean : IsCleanPresentation D) (hd : Disjoint N.Ω.bar N.Ω₀.bar)
    {m j r s : ℕ} (J : TargetTemplate (m + j) r)
    (hleaves : ∀ k, k ∈ J.leaves ↔ k.val < m) {c : Fin (m + j) → V}
    (P : SubdivisionPaths S.G c J.a J.b) (hcinj : Function.Injective c)
    (hLeaf : ∀ i ∈ J.leaves, c i ∈ N.Ω.bar) (hMarked : N.Ω.bar ⊆ range c)
    (hCore : ∀ i ∉ J.leaves, c i ∈ V(T.G) \ N.Ω₀.bar)
    (hshared : Pairwise fun i j => V(P.path i) ∩ V(P.path j) ⊆ V(T.G) \ N.Ω₀.bar)
    (hout : ∀ i, J.a i ∈ J.leaves → J.b i ∈ J.leaves → ¬ P.path i ≤ N.G)
    {C : Fin s → Graph V E} (hC : N.IsNest D C) (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    (hNo : ∀ j (R : InnerReturn D) i, R.graph ≤ P.path i → Disjoint V(R.graph) V(C j)) :
    ∃ (c' : Fin (m + j) → V) (Qc : SubdivisionPaths S.G c' J.a J.b)
      (L : Fin m → Graph V E),
      Function.Injective c' ∧ (∀ v, c' v ∈ ⋃ i, V(Qc.path i)) ∧
      (∀ i, IsFromToPathWithEnds N.G (L i) N.Ω.bar N.Ω₀.bar (c (i.castAdd j)) (c' (i.castAdd j))) ∧
      (Pairwise fun i k => Disjoint V(L i) V(L k)) ∧
      (∀ i, V(L i) ∩ (⋃ e, V(Qc.path e)) = {c' (i.castAdd j)}) ∧
      ∀ k, Disjoint V(C k) (⋃ e, V(Qc.path e)) := by
  classical
  let trim (i : Fin r) : CapPiece S T N (P.path i) (c (J.a i)) (c (J.b i))
      (J.a i ∈ J.leaves) (J.b i ∈ J.leaves) := Classical.choice
    (trim_cap_piece hcomp hd (P.ends i) (hcinj.ne (J.noLoop i)) (hLeaf _) (hLeaf _)
      (hCore _) (hCore _) ((inter_subset_inter_right _ hMarked).trans (P.centres i).subset) (hout i))
  let leaf := {v : Fin (m + j) // v ∈ J.leaves}
  let l (i : Fin m) : leaf := ⟨i.castAdd j, (hleaves _).mpr i.isLt⟩
  let I (v : leaf) : Fin r := Classical.choose (J.leafEdge v.val v.property)
  have hI (v : leaf) : (J.a (I v) = v.val ∨ J.b (I v) = v.val) ∧
      ∀ e, (J.a e = v.val ∨ J.b e = v.val) → e = I v :=
    Classical.choose_spec (J.leafEdge v.val v.property)
  let U (v : leaf) := if J.a (I v) = v.val then (trim (I v)).left else (trim (I v)).right
  let f (v : leaf) := if J.a (I v) = v.val then (trim (I v)).x else (trim (I v)).y
  let c' (v : Fin (m + j)) := if hv : v ∈ J.leaves then f ⟨v, hv⟩ else c v
  have cf (v : leaf) : c' v.val = f v := by simp [c', v.property]
  have ca (e : Fin r) : c' (J.a e) = (trim e).x := by
    by_cases h : J.a e ∈ J.leaves
    · let v : leaf := ⟨J.a e, h⟩
      have hi : e = I v := (hI v).2 e (Or.inl rfl)
      change c' v.val = (trim e).x
      rw [cf v, show f v = (if J.a (I v) = v.val then (trim (I v)).x else (trim (I v)).y) from rfl,
        ← hi, ite_eq_left rfl]
    · rw [show c' (J.a e) = c (J.a e) by simp [c', h]]
      exact ((trim e).left_kept h).symm
  have cb (e : Fin r) : c' (J.b e) = (trim e).y := by
    by_cases h : J.b e ∈ J.leaves
    · let v : leaf := ⟨J.b e, h⟩
      have hi : e = I v := (hI v).2 e (Or.inr rfl)
      change c' v.val = (trim e).y
      rw [cf v, show f v = (if J.a (I v) = v.val then (trim (I v)).x else (trim (I v)).y) from rfl,
        ← hi, ite_eq_right (J.noLoop e)]
    · rw [show c' (J.b e) = c (J.b e) by simp [c', h]]
      exact ((trim e).right_kept h).symm
  let caps (e : Fin r) := (trim e).cap
  have capPath (e : Fin r) : IsGraphPathWithEnds S.G (caps e) (c' (J.a e)) (c' (J.b e)) := by
    rw [ca, cb]
    exact (trim e).cap_path
  have capLe (e : Fin r) : caps e ≤ P.path e := (trim e).cap_le
  have hU (v : leaf) : IsFromToPathWithEnds N.G (U v) N.Ω.bar N.Ω₀.bar (c v.val) (f v) := by
    by_cases h : J.a (I v) = v.val
    · simpa [U, f, h] using (trim (I v)).left_radial (h.symm ▸ v.property)
    · have h' := (hI v).1.resolve_left h
      simpa [U, f, h, h'] using (trim (I v)).right_radial (h'.symm ▸ v.property)
  have hUL (v : leaf) : U v ≤ P.path (I v) := by
    by_cases h : J.a (I v) = v.val
    · simpa [U, h] using (trim (I v)).left_le (h.symm ▸ v.property)
    · have h' := (hI v).1.resolve_left h
      simpa [U, h] using (trim (I v)).right_le (h'.symm ▸ v.property)
  have hUM (v : leaf) : V(U v) ∩ V(caps (I v)) = {f v} := by
    by_cases h : J.a (I v) = v.val
    · simpa [caps, U, f, h] using (trim (I v)).left_meets (h.symm ▸ v.property)
    · have h' := (hI v).1.resolve_left h
      simpa [caps, U, f, h] using (trim (I v)).right_meets (h'.symm ▸ v.property)
  have hcuff : V(T.G) ∩ V(N.G) = N.Ω₀.bar := hcomp.2.2.1 ▸ hcomp.2.2.2.symm
  have coreDisjoint {z : V} (hz : z ∈ V(N.G)) (hz' : z ∈ V(T.G) \ N.Ω₀.bar) : False :=
    hz'.2 (hcuff ▸ ⟨hz'.1, hz⟩)
  have other (v : leaf) {i : Fin r} (hi : I v ≠ i) : Disjoint V(U v) V(P.path i) := by
    exact disjoint_left.mpr fun z hz hz' => coreDisjoint ((hU v).1.le.vertexSet_mono hz)
      (hshared hi ⟨(hUL v).vertexSet_mono hz, hz'⟩)
  have hUd : Pairwise fun v w : leaf => Disjoint V(U v) V(U w) := by
    intro v w hne
    by_cases hi : I v = I w
    · rcases (hI v).1 with hv | hv <;> rcases (hI w).1 with hw | hw
      · exact (hne (Subtype.ext (hv.symm.trans (hi.symm ▸ hw)))).elim
      · have hnw : J.a (I w) ≠ w.val := fun h => J.noLoop (I w) (h.trans hw.symm)
        have h := (trim (I v)).disjoint (hv.symm ▸ v.property) ((hi.symm ▸ hw).symm ▸ w.property)
        have huw : U w = (trim (I v)).right := (ite_eq_right hnw).trans
          (congrArg (fun k => (trim k).right) hi.symm)
        simpa only [huw, show U v = (trim (I v)).left from ite_eq_left hv] using h
      · have hnv : J.a (I v) ≠ v.val := fun h => J.noLoop (I v) (h.trans hv.symm)
        have h := ((trim (I v)).disjoint ((hi.symm ▸ hw).symm ▸ w.property) (hv.symm ▸ v.property)).symm
        have huw : U w = (trim (I v)).left := (ite_eq_left hw).trans
          (congrArg (fun k => (trim k).left) hi.symm)
        simpa only [huw, show U v = (trim (I v)).right from ite_eq_right hnv] using h
      · exact (hne (Subtype.ext (hv.symm.trans (hi.symm ▸ hw)))).elim
    · exact (other v hi).mono_right (hUL w).vertexSet_mono
  have hf (v : leaf) : f v ∈ N.Ω₀.bar :=
    ((hU v).2.2 ▸ mem_singleton (f v) : f v ∈ V(U v) ∩ N.Ω₀.bar).2
  have hcinj' : Function.Injective c' := by
    intro v w he
    by_cases hv : v ∈ J.leaves <;> by_cases hw : w ∈ J.leaves
    · by_contra hn
      let v' : leaf := ⟨v, hv⟩
      let w' : leaf := ⟨w, hw⟩
      have hh : f v' = f w' := (cf v').symm.trans (he.trans (cf w'))
      exact disjoint_left.mp (hUd (fun h => hn (congrArg Subtype.val h)))
        (hU v').1.right_mem (hh ▸ (hU w').1.right_mem)
    · have h : f ⟨v, hv⟩ = c w := by simpa [c', hv, hw] using he
      exact ((hCore w hw).2 (h ▸ hf ⟨v, hv⟩)).elim
    · have h : c v = f ⟨w, hw⟩ := by simpa [c', hv, hw] using he
      exact ((hCore v hv).2 (h.symm ▸ hf ⟨w, hw⟩)).elim
    · exact hcinj (by simpa [c', hv, hw] using he)
  have capCentre (i : Fin r) : V(caps i) ∩ range c' = {c' (J.a i), c' (J.b i)} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, ⟨v, rfl⟩⟩
      by_cases hv : v ∈ J.leaves
      · let l' : leaf := ⟨v, hv⟩
        have hvU : c' v ∈ V(U l') := by rw [show c' v = f l' from cf l']; exact (hU l').1.right_mem
        have hi : I l' = i := by
          by_contra hn
          exact disjoint_left.mp (other l' hn) hvU ((capLe i).vertexSet_mono hz)
        exact ((hI l').1.elim (fun h => Or.inl (congrArg c' (hi ▸ h.symm)))
          (fun h => Or.inr (congrArg c' (hi ▸ h.symm))))
      · have hcv : c' v = c v := by simp [c', hv]
        have h := (P.centres i).subset ⟨(capLe i).vertexSet_mono (hcv ▸ hz), mem_range_self v⟩
        exact h.elim (fun h => Or.inl (congrArg c' (hcinj h))) (fun h => Or.inr (congrArg c' (hcinj h)))
    · rintro _ (rfl | rfl)
      · exact ⟨(capPath i).left_mem, mem_range_self _⟩
      · exact ⟨(capPath i).right_mem, mem_range_self _⟩
  have capMeet : Pairwise fun i j => V(caps i) ∩ V(caps j) ⊆ range c' := by
    rintro i j hij z ⟨hzi, hzj⟩
    have h : z ∈ V(P.path i) ∩ V(P.path j) := ⟨(capLe i).vertexSet_mono hzi, (capLe j).vertexSet_mono hzj⟩
    have h' := hshared hij h
    obtain ⟨v, rfl⟩ := P.meet hij h
    have hv : v ∉ J.leaves := fun hv => coreDisjoint (N.bar_subset (hLeaf v hv)) h'
    exact ⟨v, by simp [c', hv]⟩
  have hcentreCap (v : Fin (m + j)) : c' v ∈ ⋃ i, V(caps i) := by
    obtain ⟨e, h | h⟩ := J.exists_incident_edge v
    · exact mem_iUnion.mpr ⟨e, h ▸ (capPath e).left_mem⟩
    · exact mem_iUnion.mpr ⟨e, h ▸ (capPath e).right_mem⟩
  refine ⟨c', ⟨caps, capPath, capCentre, capMeet⟩, U ∘ l, hcinj', hcentreCap, ?_, ?_, ?_, ?_⟩
  · intro i
    change IsFromToPathWithEnds N.G (U (l i)) N.Ω.bar N.Ω₀.bar (c (l i).val) (c' (l i).val)
    rw [cf]
    exact hU (l i)
  · intro i k hn
    exact hUd (fun h => hn (Fin.ext (congrArg (fun v : leaf => v.val.val) h)))
  · intro i
    let v := l i
    rw [show c' (i.castAdd j) = f v from cf v]
    refine subset_antisymm ?_ (by
      rw [← hUM v]
      exact inter_subset_inter_right _ (subset_iUnion (fun e => V(caps e)) (I v)))
    rintro z ⟨hzU, hz⟩
    obtain ⟨e, hzC⟩ := mem_iUnion.mp hz
    by_cases he : I v = e
    · subst e
      exact hUM v ▸ ⟨hzU, hzC⟩
    · exact (disjoint_left.mp (other v he) hzU ((capLe e).vertexSet_mono hzC)).elim
  · intro k
    rw [disjoint_iUnion_right]
    intro e
    exact (path_between_core_vertices_avoids_ring hcomp hclean (trim e).cap_path (trim e).x_core
      (trim e).y_core (hC.1 k).1 (hCi k) (fun R hR => hNo k R e (hR.trans (capLe e)))).symm

end Paper2.ExtLinkages
