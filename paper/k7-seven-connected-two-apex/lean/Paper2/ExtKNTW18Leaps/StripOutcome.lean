module

public import Paper2.ExtKNTW18Leaps.TripodTunnel
public import Paper2.ExtKNTW18Leaps.StableStrip

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set List Graph GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type}

private theorem no_long_chord {G : Graph V E} {n : ℕ} {r : Fin n → V}
    (h : ∀ i j, G.Adj (r i) (r j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    {a b c : V} (hsub : [a,b,c] <+ List.ofFn r) : ¬ G.Adj a c := by
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let j (t : Fin 3) : Fin n := Fin.cast (List.length_ofFn (f := r)) (f t)
  have compute (t : Fin 3) : (List.ofFn r).get (f t) = r (j t) := by
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have hx : a = r (j 0) := (hf 0).trans (compute 0)
  have hy : c = r (j 2) := (hf 2).trans (compute 2)
  have hp : (j 0).val < (j 1).val := f.strictMono (by decide : (0 : Fin 3) < 1)
  have hq : (j 1).val < (j 2).val := f.strictMono (by decide : (1 : Fin 3) < 2)
  intro ha
  have he := (h (j 0) (j 2) (hx ▸ hy ▸ ha)).2
  omega

/-- A high-contact cross in a strip that retains its interior edges
gives either a two-contact cross or a tripod with an escape in the
whole society. The bordering bump may be listed in either direction. -/
theorem RimCross.two_contacts_or_global_tripod_escape
    {S T : Society V E} {X Y : Set V} {n m : ℕ}
    (R : OrderedLinkage S.G X Y n) (i : Fin n) (r : Fin m → V)
    (hr : Function.Injective r) (hrange : range r = range (R.vertex i)) {B : List V}
    (C : RimCross T.G (List.ofFn r ++ B))
    (hle : T.G ≤ S.G) (hc : S.IsKConnected 4)
    (hRim : T.Ω.IsOrbitList (List.ofFn r ++ B)) (hframe : R.frame ∩ V(T.G) = T.Ω.bar)
    (hlink : ∀ e x y, S.G.IsLink e x y → x ∈ V(T.G) \ T.Ω.bar → T.G.IsLink e x y)
    (hFG : R.frame ⊆ V(S.G)) (hbar : S.Ω.bar ⊆ R.frame)
    (hbarRail : ∀ i, r i ∈ S.Ω.bar → i.val = 0 ∨ i.val + 1 = m)
    (hstable : V(S.G) \ R.frame ⊆ R.StableOutside)
    (hchord : ∀ i j, S.G.Adj (r i) (r j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (hcount : 3 ≤ ((V(C.P) ∪ V(C.Q)) ∩ range r).ncard) :
    (∃ D : RimCross T.G (List.ofFn r ++ B), [D.a,D.b] <+ List.ofFn r ∧ [D.c,D.d] <+ B) ∨
      ∃ (y z : V) (K : TripodPath S.G y z) (U : FrameTripod S.G R.frame r y z K),
        z ∈ B ∧ (y ∈ R.frame → y = z) ∧ Nonempty U.Escape := by
  have hI : ({x | x ∈ List.ofFn r} : Set V) = range r := Set.ext fun _ => List.mem_ofFn
  have hd (x : V) (hx : x ∈ V(T.G)) : x ∈ R.frame ↔ x ∈ List.ofFn r ++ B := by
    constructor
    · intro h
      exact (show x ∈ {z | z ∈ List.ofFn r ++ B} from hRim.2.2.1.symm ▸ hframe ▸ ⟨h,hx⟩)
    · intro h
      exact ((hframe.symm ▸ hRim.2.2.1 ▸
        (show x ∈ {z | z ∈ List.ofFn r ++ B} from h)) : x ∈ R.frame ∩ V(T.G)).1
  have hkeep : ∀ e x y, S.G.IsLink e x y →
      x ∈ V(T.G) \ {v | v ∈ List.ofFn r ++ B} → T.G.IsLink e x y := by
    intro e x y h hx
    exact hlink e x y h (hRim.2.2.1 ▸ hx)
  have same (x : V) (hx : x ∈ List.ofFn r) (y : V) (hy : y ∈ List.ofFn r) :
      R.SameClass x y := Or.inr ⟨i, (hI.trans hrange) ▸ hx, (hI.trans hrange) ▸ hy⟩
  rcases C.two_contacts_or_tripod_of_closed_strip R hle hd hkeep same hstable
    (fun a b c habc hadj => no_long_chord hchord habc (hadj.mono hle)) hRim.1
    (hI.symm ▸ hcount) with h | ⟨D, hD, hz, J, x, y, hJ, hJP, hJQ, hxa, hxc, hyb, hJf⟩
  · exact Or.inl h
  apply Or.inr
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hD
  let j (t : Fin 3) : Fin m := Fin.cast (List.length_ofFn (f := r)) (f t)
  have compute (t : Fin 3) : (List.ofFn r).get (f t) = r (j t) := by
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    rfl
  have ha : D.a = r (j 0) := (hf 0).trans (compute 0)
  have hb : D.b = r (j 1) := (hf 1).trans (compute 1)
  have hcc : D.c = r (j 2) := (hf 2).trans (compute 2)
  have h₀₁ : j 0 < j 1 := f.strictMono (by decide : (0 : Fin 3) < 1)
  have h₁₂ : j 1 < j 2 := f.strictMono (by decide : (1 : Fin 3) < 2)
  have hx : x ∈ V(D.P) :=
    (show x ∈ V(J) ∩ V(D.P) from hJP.symm ▸ mem_singleton x).2
  have hy : y ∈ V(D.Q) :=
    (show y ∈ V(J) ∩ V(D.Q) from hJQ.symm ▸ mem_singleton y).2
  have Pclean (w : V) (hw : w ∈ V(D.P)) (hf : w ∈ R.frame) : w = D.a ∨ w = D.c :=
    D.cleanP ⟨hw,(hd w (D.pathP.le.vertexSet_mono hw)).mp hf⟩
  have Qclean (w : V) (hw : w ∈ V(D.Q)) (hf : w ∈ R.frame) : w = D.b ∨ w = D.d :=
    D.cleanQ ⟨hw,(hd w (D.pathQ.le.vertexSet_mono hw)).mp hf⟩
  obtain ⟨K,⟨U⟩,hyF⟩ := FrameTripod.exists_of_cross_paths h₀₁ h₁₂
    ⟨D.P,ha ▸ hcc ▸ D.pathP.mono hle⟩ ⟨D.Q,hb ▸ D.pathQ.mono hle⟩ ⟨J,hJ.mono hle⟩
    hx hy (fun h => (Pclean x hx h).elim hxa hxc) (hb ▸ hyb) D.disjoint
    (fun w hw h => show w ∈ ({x} : Set V) from hJP ▸ ⟨h,hw⟩)
    (fun w hw h => show w ∈ ({y} : Set V) from hJQ ▸ ⟨h,hw⟩)
    (fun w hw hf => ha ▸ hcc ▸ Pclean w hw hf) (fun w hw hf => hb ▸ Qclean w hw hf)
    (fun w hw hf => hJf ⟨hw,(hd w (hJ.le.vertexSet_mono hw)).mp hf⟩)
  have hrF : range r ⊆ R.frame := fun t ht => Or.inr (mem_iUnion.mpr ⟨i,hrange ▸ ht⟩)
  have stable_exit (w : V) (hw : w ∈ V(S.G)) (hwF : w ∉ R.frame) :
      ∃ a ∈ R.frame \ range r, ∃ W : GraphWalk S.G w a, ∀ v ∈ W.support, v ∈ R.frame → v = a := by
    obtain ⟨a,b,ha,hb,hne⟩ := hstable ⟨hw,hwF⟩
    have off_rail : ∃ a ∉ range r, R.Attaches w a := by
      by_cases ha' : a ∈ range r
      · exact ⟨b, fun hb' => hne (Or.inr ⟨i,hrange ▸ ha',hrange ▸ hb'⟩),hb⟩
      · exact ⟨a,ha',ha⟩
    obtain ⟨a,ha,hFa,u,W,hW,e,he⟩ := off_rail
    refine ⟨a,⟨hFa,ha⟩, W.append (.cons he (.nil he.right_mem)), fun v hv hF => ?_⟩
    rcases (GraphWalk.mem_support_append W _).mp hv with h | h
    · exact (hW v h hF).elim
    · change v ∈ [u,a] at h
      rcases (List.mem_cons.mp h) with h | h
      · exact (hW u W.end_mem_support (h ▸ hF)).elim
      · exact List.mem_singleton.mp h
  have hzRail : D.d ∉ range r := fun h =>
    (List.nodup_append.mp hRim.1).2.2 _ (List.mem_ofFn.mpr h) _ hz rfl
  obtain ⟨v,K,U,hv,E⟩ := U.exists_escape hc hr hrF hFG hbar hbarRail hchord
    stable_exit hyF hzRail
  exact ⟨v,D.d,K,U,hz,hv,E⟩

end Paper2.ExtKNTW18Leaps
