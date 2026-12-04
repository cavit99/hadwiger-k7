module

public import Paper2.ExtKNTW18Leaps.HighContactStrip
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section9

@[expose] public section

open Set Graph GraphMinor.GM09 GraphMinor.Surface

namespace Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

/-- A path subgraph together with its specified ends. -/
abbrev TripodPath (G : Graph V E) (s t : V) := {P // IsGraphPathWithEnds G P s t}

namespace TripodPath

variable {s t u : V}

private def verts (P : TripodPath G s t) : Set V := V(P.val)

private theorem left_mem (P : TripodPath G s t) : s ∈ P.verts := P.property.left_mem

private theorem right_mem (P : TripodPath G s t) : t ∈ P.verts := P.property.right_mem

private def reverse (P : TripodPath G s t) : TripodPath G t s := ⟨P.val, P.property.symm⟩

@[simp] private def renameLeft (P : TripodPath G s t) (h : s = u) : TripodPath G u t :=
  ⟨P.val, h ▸ P.property⟩

@[simp] private theorem verts_reverse (P : TripodPath G s t) : P.reverse.verts = P.verts := rfl

private def append (P : TripodPath G s t) (Q : TripodPath G t u)
    (h : ∀ v ∈ P.verts, v ∈ Q.verts → v = t) : TripodPath G s u :=
  ⟨subgraphUnion G P.val Q.val, P.property.subgraphUnion Q.property
    (Subset.antisymm (fun x hx => h x hx.1 hx.2)
      (singleton_subset_iff.mpr ⟨P.right_mem, Q.left_mem⟩))⟩

@[simp] private theorem verts_append (P : TripodPath G s t) (Q : TripodPath G t u)
    (h : ∀ v ∈ P.verts, v ∈ Q.verts → v = t) :
    (P.append Q h).verts = P.verts ∪ Q.verts := rfl

private theorem split (P : TripodPath G s t) (hu : u ∈ P.verts) :
    ∃ (A : TripodPath G s u) (B : TripodPath G u t),
      A.verts ∪ B.verts = P.verts ∧
      ∀ v ∈ A.verts, v ∈ B.verts → v = u := by
  obtain ⟨A, B, _, _, hA, hB, hU, hV, _⟩ := P.property.exists_split_at hu
  refine ⟨⟨A,hA.mono P.property.le⟩, ⟨B,hB.mono P.property.le⟩, ?_,
    fun v hvA hvB => (show v ∈ ({u} : Set V) from hV ▸ (⟨hvA,hvB⟩ : v ∈ V(A) ∩ V(B)))⟩
  exact congrArg Graph.vertexSet hU

end TripodPath

/-- A tripod over a frame consists of a rail-to-rail chord, a rail-to-frame
path and a joining path. The chord and the rail-to-frame path have split
points `x` and `y`. The latter path's segment from `y` to `z` is its leg. -/
structure FrameTripod (G : Graph V E) (F : Set V) {n : ℕ} (r : Fin n → V)
    (y z : V) (L : TripodPath G y z) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a < b
  bc : b < c
  x : V
  x_off : x ∉ F
  x_ne : x ≠ y
  A : TripodPath G (r a) x
  C : TripodPath G (r c) x
  B : TripodPath G (r b) y
  J : TripodPath G x y
  cleanA : ∀ v ∈ V(A.val), v ∈ F → v = r a
  cleanC : ∀ v ∈ V(C.val), v ∈ F → v = r c
  cleanB : ∀ v ∈ V(B.val), v ∈ F → v = r b ∨ v = y
  cleanJ : ∀ v ∈ V(J.val), v ∈ F → v = y
  cleanL : ∀ v ∈ V(L.val), v ∈ F → v = y ∨ v = z
  meetAC : ∀ v ∈ V(A.val), v ∈ V(C.val) → v = x
  meetAB : Disjoint V(A.val) V(B.val)
  meetCB : Disjoint V(C.val) V(B.val)
  meetAJ : ∀ v ∈ V(A.val), v ∈ V(J.val) → v = x
  meetCJ : ∀ v ∈ V(C.val), v ∈ V(J.val) → v = x
  meetBJ : ∀ v ∈ V(B.val), v ∈ V(J.val) → v = y
  meetAL : Disjoint V(A.val) V(L.val)
  meetCL : Disjoint V(C.val) V(L.val)
  meetBL : ∀ v ∈ V(B.val), v ∈ V(L.val) → v = y
  meetJL : ∀ v ∈ V(J.val), v ∈ V(L.val) → v = y

namespace FrameTripod

variable {F : Set V} {n : ℕ} {r : Fin n → V} {y z : V} {L : TripodPath G y z}

/-- The tripod up to its fixed leg, including the leg's initial vertex. -/
def body (T : FrameTripod G F r y z L) : Set V :=
  V(T.A.val) ∪ V(T.C.val) ∪ V(T.B.val) ∪ V(T.J.val)

private theorem body_mem_iff (T : FrameTripod G F r y z L) {v : V} :
    v ∈ T.body ↔ v ∈ T.A.verts ∨ v ∈ T.C.verts ∨ v ∈ T.B.verts ∨ v ∈ T.J.verts := by
  simp only [body, TripodPath.verts, mem_union]; tauto

private theorem mem_body_of_left (T : FrameTripod G F r y z L) {v : V} :
    v ∈ T.A.verts → v ∈ T.body := fun h => T.body_mem_iff.mpr (Or.inl h)

private theorem mem_body_of_right (T : FrameTripod G F r y z L) {v : V} :
    v ∈ T.C.verts → v ∈ T.body := fun h => T.body_mem_iff.mpr (Or.inr (Or.inl h))

private theorem mem_body_of_stem (T : FrameTripod G F r y z L) {v : V} :
    v ∈ T.B.verts → v ∈ T.body := fun h => T.body_mem_iff.mpr (Or.inr (Or.inr (Or.inl h)))

private theorem mem_body_of_join (T : FrameTripod G F r y z L) {v : V} :
    v ∈ T.J.verts → v ∈ T.body := fun h => T.body_mem_iff.mpr (Or.inr (Or.inr (Or.inr h)))


private theorem body_inter_leg (T : FrameTripod G F r y z L) {v : V} (hv : v ∈ T.body)
    (hL : v ∈ V(L.val)) : v = y := by
  rcases T.body_mem_iff.mp hv with h | h | h | h
  · exact (Set.disjoint_left.mp T.meetAL h hL).elim
  · exact (Set.disjoint_left.mp T.meetCL h hL).elim
  · exact T.meetBL _ h hL
  · exact T.meetJL _ h hL

private def reverse (T : FrameTripod G F r y z L) :
    FrameTripod G F (fun i => r i.rev) y z L where
  a := T.c.rev
  b := T.b.rev
  c := T.a.rev
  ab := Fin.rev_lt_rev.mpr T.bc
  bc := Fin.rev_lt_rev.mpr T.ab
  x := T.x
  x_off := T.x_off
  x_ne := T.x_ne
  A := T.C.renameLeft (by simp)
  C := T.A.renameLeft (by simp)
  B := T.B.renameLeft (by simp)
  J := T.J
  cleanA := by simpa using T.cleanC
  cleanC := by simpa using T.cleanA
  cleanB := by simpa using T.cleanB
  cleanJ := T.cleanJ
  cleanL := T.cleanL
  meetAC := by
    have h (v) (hv : v ∈ V(T.C.val)) (hw : v ∈ V(T.A.val)) := T.meetAC v hw hv
    simpa using h
  meetAB := by simpa using T.meetCB
  meetCB := by simpa using T.meetAB
  meetAJ := by simpa using T.meetCJ
  meetCJ := by simpa using T.meetAJ
  meetBJ := by simpa using T.meetBJ
  meetAL := by simpa using T.meetCL
  meetCL := by simpa using T.meetAL
  meetBL := by simpa using T.meetBL
  meetJL := T.meetJL

@[simp] private theorem body_reverse (T : FrameTripod G F r y z L) :
    T.reverse.body = T.body := by
  simp [body, reverse, union_comm V(T.C.val) V(T.A.val)]

private theorem shortened_leg_of_left_wing (T : FrameTripod G F r y z L)
    {u v : V} (P : TripodPath G u v)
    (hu : u ∈ T.A.verts) (huF : u ∉ F) (hyF : y ∉ F)
    (hv : v ∈ L.verts) (hvy : v ≠ y)
    (hPB : ∀ w ∈ P.verts, w ∈ T.body → w = u)
    (hPL : ∀ w ∈ P.verts, w ∈ L.verts → w = v)
    (hPF : ∀ w ∈ P.verts, w ∈ F → w = u ∨ w = v) :
    ∃ K : TripodPath G v z, K.verts ⊂ L.verts ∧ Nonempty (FrameTripod G F r v z K) := by
  obtain ⟨H,K,hHK,hHKmeet⟩ := L.split hv
  obtain ⟨A,D,hAD,hADmeet⟩ := T.A.split hu
  have hHV : H.verts ⊆ L.verts := hHK ▸ subset_union_left
  have hKV : K.verts ⊆ L.verts := hHK ▸ subset_union_right
  have hAV : A.verts ⊆ T.A.verts := hAD ▸ subset_union_left
  have hDV : D.verts ⊆ T.A.verts := hAD ▸ subset_union_right
  have hDclean : ∀ w ∈ D.verts, w ∉ F := by
    intro w hw hF
    have he : w = r T.a := T.cleanA w (hDV hw) hF
    exact huF ((hADmeet w (he ▸ A.left_mem) hw) ▸ hF)
  have hCjoin : ∀ w ∈ T.C.verts, w ∈ D.reverse.verts → w = T.x :=
    fun w hw hD => T.meetAC w (hDV hD) hw
  have hBjoin : ∀ w ∈ T.B.verts, w ∈ H.verts → w = y :=
    fun w hw hH => T.meetBL w hw (hHV hH)
  have hyK : y ∉ K.verts := fun h => hvy (hHKmeet y H.left_mem h).symm
  have hzH : z ∈ H.verts → z = v := fun h => hHKmeet z h K.right_mem
  refine ⟨K, (ssubset_iff_of_subset hKV).mpr ⟨y,L.left_mem,hyK⟩, ⟨{
    a := T.a, b := T.b, c := T.c, ab := T.ab, bc := T.bc
    x := u, x_off := huF
    x_ne := fun he => hvy (he ▸ T.body_inter_leg (T.mem_body_of_left hu) (he.symm ▸ hv))
    A := A, C := T.C.append D.reverse hCjoin, B := T.B.append H hBjoin, J := P
    cleanA := fun w hw hF => T.cleanA w (hAV hw) hF
    cleanC := ?_, cleanB := ?_, cleanJ := ?_, cleanL := ?_
    meetAC := ?_, meetAB := ?_, meetCB := ?_, meetAJ := ?_, meetCJ := ?_, meetBJ := ?_
    meetAL := T.meetAL.mono hAV hKV, meetCL := ?_, meetBL := ?_, meetJL := ?_ }⟩⟩
  · intro w hw hF
    rcases (show w ∈ T.C.verts ∪ D.verts from hw) with hC | hD
    · exact T.cleanC w hC hF
    · exact (hDclean w hD hF).elim
  · intro w hw hF
    rcases (show w ∈ T.B.verts ∪ H.verts from hw) with hB | hH
    · rcases T.cleanB w hB hF with he | he
      · exact Or.inl he
      · exact (hyF (he ▸ hF)).elim
    · rcases T.cleanL w (hHV hH) hF with he | he
      · exact (hyF (he ▸ hF)).elim
      · exact Or.inr (he.trans (hzH (he ▸ hH)))
  · intro w hw hwF
    exact (hPF w hw hwF).resolve_left (fun h => huF (h ▸ hwF))
  · intro w hw hwF
    exact Or.inr ((T.cleanL w (hKV hw) hwF).resolve_left (fun h => hyK (h ▸ hw)))
  · intro w hw hC
    rcases (show w ∈ T.C.verts ∪ D.verts from hC) with hC | hD
    · have he := T.meetAC w (hAV hw) hC
      exact hADmeet w hw (he.symm ▸ D.right_mem)
    · exact hADmeet w hw hD
  · rw [Set.disjoint_left]
    intro w hw hB
    rcases (show w ∈ T.B.verts ∪ H.verts from hB) with hB | hH
    · exact Set.disjoint_left.mp T.meetAB (hAV hw) hB
    · exact Set.disjoint_left.mp T.meetAL (hAV hw) (hHV hH)
  · rw [Set.disjoint_left]
    intro w hC hB
    rcases (show w ∈ T.C.verts ∪ D.verts from hC) with hC | hD <;>
      rcases (show w ∈ T.B.verts ∪ H.verts from hB) with hB | hH
    · exact Set.disjoint_left.mp T.meetCB hC hB
    · exact Set.disjoint_left.mp T.meetCL hC (hHV hH)
    · exact Set.disjoint_left.mp T.meetAB (hDV hD) hB
    · exact Set.disjoint_left.mp T.meetAL (hDV hD) (hHV hH)
  · exact fun w hA hw => hPB w hw (T.mem_body_of_left (hAV hA))
  · intro w hC hw
    exact (show w ∈ T.C.verts ∪ D.verts from hC).elim
      (fun h => hPB w hw (T.mem_body_of_right h))
      (fun h => hPB w hw (T.mem_body_of_left (hDV h)))
  · intro w hB hw
    rcases (show w ∈ T.B.verts ∪ H.verts from hB) with hB | hH
    · have he := hPB w hw (T.mem_body_of_stem hB)
      exact (Set.disjoint_left.mp T.meetAB hu (he ▸ hB)).elim
    · exact hPL w hw (hHV hH)
  · rw [Set.disjoint_left]
    intro w hC hK
    exact (show w ∈ T.C.verts ∪ D.verts from hC).elim
      (fun h => Set.disjoint_left.mp T.meetCL h (hKV hK))
      (fun h => Set.disjoint_left.mp T.meetAL (hDV h) (hKV hK))
  · intro w hB hK
    rcases (show w ∈ T.B.verts ∪ H.verts from hB) with hB | hH
    · exact (hyK ((T.meetBL w hB (hKV hK)) ▸ hK)).elim
    · exact hHKmeet w hH hK
  · exact fun w hw hK => hPL w hw (hKV hK)


private theorem shortened_leg_of_new_stem (T : FrameTripod G F r y z L)
    {v : V} {b : Fin n} (B : TripodPath G (r b) v)
    (hab : T.a < b) (hbc : b < T.c) (hyF : y ∉ F)
    (hv : v ∈ L.verts) (hvy : v ≠ y)
    (hAB : Disjoint T.A.verts B.verts) (hCB : Disjoint T.C.verts B.verts)
    (hBJ : Disjoint B.verts T.J.verts)
    (hBL : ∀ w ∈ B.verts, w ∈ L.verts → w = v)
    (hBF : ∀ w ∈ B.verts, w ∈ F → w = r b ∨ w = v) :
    ∃ K : TripodPath G v z, K.verts ⊂ L.verts ∧ Nonempty (FrameTripod G F r v z K) := by
  obtain ⟨H,K,hHK,hHKmeet⟩ := L.split hv
  have hHV : H.verts ⊆ L.verts := hHK ▸ subset_union_left
  have hKV : K.verts ⊆ L.verts := hHK ▸ subset_union_right
  have hJH : ∀ w ∈ T.J.verts, w ∈ H.verts → w = y := fun w hw hw' => T.meetJL w hw (hHV hw')
  have hyK : y ∉ K.verts := fun h => hvy (hHKmeet y H.left_mem h).symm
  have hxv : T.x ≠ v := fun h => Set.disjoint_left.mp T.meetAL T.A.right_mem (h.symm ▸ hv)
  refine ⟨K, (ssubset_iff_of_subset hKV).mpr ⟨y,L.left_mem,hyK⟩, ⟨{
    a := T.a, b := b, c := T.c, ab := hab, bc := hbc
    x := T.x, x_off := T.x_off, x_ne := hxv
    A := T.A, C := T.C, B := B, J := T.J.append H hJH
    cleanA := T.cleanA, cleanC := T.cleanC, cleanB := hBF, cleanJ := ?_, cleanL := ?_
    meetAC := T.meetAC, meetAB := hAB, meetCB := hCB, meetAJ := ?_, meetCJ := ?_, meetBJ := ?_
    meetAL := T.meetAL.mono_right hKV, meetCL := T.meetCL.mono_right hKV,
    meetBL := fun w hw hK => hBL w hw (hKV hK), meetJL := ?_ }⟩⟩
  · intro w hw hwF
    rcases (show w ∈ T.J.verts ∪ H.verts from hw) with hJ | hH
    · exact (hyF ((T.cleanJ w hJ hwF) ▸ hwF)).elim
    · have he := (T.cleanL w (hHV hH) hwF).resolve_left (fun h => hyF (h ▸ hwF))
      exact he.trans (hHKmeet z (he ▸ hH) K.right_mem)
  · exact fun w hw hwF =>
      Or.inr ((T.cleanL w (hKV hw) hwF).resolve_left (fun h => hyK (h ▸ hw)))
  · intro w hw hJ
    exact (show w ∈ T.J.verts ∪ H.verts from hJ).elim (T.meetAJ w hw)
      (fun h => (disjoint_left.mp T.meetAL hw (hHV h)).elim)
  · intro w hw hJ
    exact (show w ∈ T.J.verts ∪ H.verts from hJ).elim (T.meetCJ w hw)
      (fun h => (disjoint_left.mp T.meetCL hw (hHV h)).elim)
  · intro w hw hJ
    exact (show w ∈ T.J.verts ∪ H.verts from hJ).elim
      (fun h => (disjoint_left.mp hBJ hw h).elim) (fun h => hBL w hw (hHV h))
  · intro w hw hK
    exact (show w ∈ T.J.verts ∪ H.verts from hw).elim
      (fun h => (hyK ((T.meetJL w h (hKV hK)) ▸ hK)).elim) (fun h => hHKmeet w h hK)

private theorem shortened_leg_of_join_attachment (T : FrameTripod G F r y z L)
    {u v : V} (P : TripodPath G u v)
    (hu : u ∈ T.J.verts) (hyF : y ∉ F) (huy : u ≠ y)
    (hv : v ∈ L.verts) (hvy : v ≠ y)
    (hPB : ∀ w ∈ P.verts, w ∈ T.body → w = u)
    (hPL : ∀ w ∈ P.verts, w ∈ L.verts → w = v)
    (hPF : ∀ w ∈ P.verts, w ∈ F → w = u ∨ w = v) :
    ∃ K : TripodPath G v z, K.verts ⊂ L.verts ∧ Nonempty (FrameTripod G F r v z K) := by
  obtain ⟨H,K,hHK,hHKmeet⟩ := L.split hv
  obtain ⟨J,D,hJD,hJDmeet⟩ := T.J.split hu
  have hHV : H.verts ⊆ L.verts := hHK ▸ subset_union_left
  have hKV : K.verts ⊆ L.verts := hHK ▸ subset_union_right
  have hJV : J.verts ⊆ T.J.verts := hJD ▸ subset_union_left
  have hyJ : y ∉ J.verts := fun h => huy (hJDmeet y h D.right_mem).symm
  have huF : u ∉ F := fun h => huy (T.cleanJ u hu h)
  have hJP : ∀ w ∈ J.verts, w ∈ P.verts → w = u :=
    fun w hw hw' => hPB w hw' (T.mem_body_of_join (hJV hw))
  have hBH : ∀ w ∈ T.B.verts, w ∈ H.verts → w = y := fun w hw hw' => T.meetBL w hw (hHV hw')
  have hyK : y ∉ K.verts := fun h => hvy (hHKmeet y H.left_mem h).symm
  have hxv : T.x ≠ v := fun h => Set.disjoint_left.mp T.meetAL T.A.right_mem (h.symm ▸ hv)
  refine ⟨K, (ssubset_iff_of_subset hKV).mpr ⟨y,L.left_mem,hyK⟩, ⟨{
    a := T.a, b := T.b, c := T.c, ab := T.ab, bc := T.bc
    x := T.x, x_off := T.x_off, x_ne := hxv
    A := T.A, C := T.C, B := T.B.append H hBH, J := J.append P hJP
    cleanA := T.cleanA, cleanC := T.cleanC, cleanB := ?_, cleanJ := ?_, cleanL := ?_
    meetAC := T.meetAC, meetAB := ?_, meetCB := ?_, meetAJ := ?_, meetCJ := ?_, meetBJ := ?_
    meetAL := T.meetAL.mono_right hKV, meetCL := T.meetCL.mono_right hKV, meetBL := ?_, meetJL := ?_ }⟩⟩
  · intro w hw hwF
    rcases (show w ∈ T.B.verts ∪ H.verts from hw) with hB | hH
    · exact Or.inl ((T.cleanB w hB hwF).resolve_right (fun h => hyF (h ▸ hwF)))
    · have he := (T.cleanL w (hHV hH) hwF).resolve_left (fun h => hyF (h ▸ hwF))
      exact Or.inr (he.trans (hHKmeet z (he ▸ hH) K.right_mem))
  · intro w hw hwF
    rcases (show w ∈ J.verts ∪ P.verts from hw) with hJ | hP
    · exact (hyF ((T.cleanJ w (hJV hJ) hwF) ▸ hwF)).elim
    · exact (hPF w hP hwF).resolve_left (fun h => huF (h ▸ hwF))
  · exact fun w hw hwF =>
      Or.inr ((T.cleanL w (hKV hw) hwF).resolve_left (fun h => hyK (h ▸ hw)))
  · rw [Set.disjoint_left]
    intro w hw hB
    exact (show w ∈ T.B.verts ∪ H.verts from hB).elim (disjoint_left.mp T.meetAB hw)
      (fun h => disjoint_left.mp T.meetAL hw (hHV h))
  · rw [Set.disjoint_left]
    intro w hw hB
    exact (show w ∈ T.B.verts ∪ H.verts from hB).elim (disjoint_left.mp T.meetCB hw)
      (fun h => disjoint_left.mp T.meetCL hw (hHV h))
  · intro w hw hJ
    rcases (show w ∈ J.verts ∪ P.verts from hJ) with hJ | hP
    · exact T.meetAJ w hw (hJV hJ)
    · exact (hPB w hP (T.mem_body_of_left hw)).trans (T.meetAJ u (by
        rwa [← hPB w hP (T.mem_body_of_left hw)]) hu)
  · intro w hw hJ
    rcases (show w ∈ J.verts ∪ P.verts from hJ) with hJ | hP
    · exact T.meetCJ w hw (hJV hJ)
    · exact (hPB w hP (T.mem_body_of_right hw)).trans (T.meetCJ u (by
        rwa [← hPB w hP (T.mem_body_of_right hw)]) hu)
  · intro w hw hJ
    rcases (show w ∈ T.B.verts ∪ H.verts from hw) with hB | hH <;>
      rcases (show w ∈ J.verts ∪ P.verts from hJ) with hJ | hP
    · exact (hyJ ((T.meetBJ w hB (hJV hJ)) ▸ hJ)).elim
    · have he := hPB w hP (T.mem_body_of_stem hB)
      exact (huy (T.meetBJ u (he ▸ hB) hu)).elim
    · exact (hyJ ((T.meetJL w (hJV hJ) (hHV hH)) ▸ hJ)).elim
    · exact hPL w hP (hHV hH)
  · intro w hw hK
    exact (show w ∈ T.B.verts ∪ H.verts from hw).elim
      (fun h => (hyK ((T.meetBL w h (hKV hK)) ▸ hK)).elim) (fun h => hHKmeet w h hK)
  · intro w hw hK
    exact (show w ∈ J.verts ∪ P.verts from hw).elim
      (fun h => (hyK ((T.meetJL w (hJV h) (hKV hK)) ▸ hK)).elim) (fun h => hPL w h (hKV hK))

/-- A clean connection into the leg beyond its first vertex gives a
tripod whose leg is a strict suffix. The connection can start at any
non-frame vertex of the tripod or at any sheltered rail vertex. -/
theorem shortened_leg_of_attachment (T : FrameTripod G F r y z L)
    (hr : Function.Injective r) (hrF : range r ⊆ F) {u v : V} (P : TripodPath G u v)
    (hyF : y ∉ F) (huy : u ≠ y) (hv : v ∈ V(L.val)) (hvy : v ≠ y)
    (hu : (u ∈ T.body ∧ u ∉ F) ∨ ∃ b, T.a < b ∧ b < T.c ∧ u = r b)
    (hPB : ∀ w ∈ V(P.val), w ∈ T.body → w = u)
    (hPL : ∀ w ∈ V(P.val), w ∈ V(L.val) → w = v)
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = u ∨ w = v) :
    ∃ K : TripodPath G v z, V(K.val) ⊂ V(L.val) ∧ Nonempty (FrameTripod G F r v z K) := by
  rcases hu with ⟨hu,huF⟩ | ⟨b,hab,hbc,rfl⟩
  · rcases T.body_mem_iff.mp hu with ha | hc | hb | hj
    · exact T.shortened_leg_of_left_wing P ha huF hyF hv hvy hPB hPL hPF
    · have hc' : u ∈ T.reverse.A.verts := hc
      obtain ⟨K,hK,⟨Q⟩⟩ := T.reverse.shortened_leg_of_left_wing P hc' huF hyF hv hvy
        (fun w hw hb => hPB w hw (T.body_reverse ▸ hb)) hPL hPF
      exact ⟨K,hK,⟨by simpa only [Fin.rev_rev] using Q.reverse⟩⟩
    · obtain ⟨B,D,hBD,hBDmeet⟩ := T.B.split hb
      have hBV : B.verts ⊆ T.B.verts := hBD ▸ subset_union_left
      have hyB : y ∉ B.verts := fun h => huy (hBDmeet y h D.right_mem).symm
      have hBP : ∀ w ∈ B.verts, w ∈ P.verts → w = u :=
        fun w hw hw' => hPB w hw' (T.mem_body_of_stem (hBV hw))
      refine T.shortened_leg_of_new_stem (B.append P hBP) T.ab T.bc hyF hv hvy ?_ ?_ ?_ ?_ ?_
      · rw [disjoint_left]
        intro w hw hmem
        exact (show w ∈ B.verts ∪ P.verts from hmem).elim
          (fun h => disjoint_left.mp T.meetAB hw (hBV h))
          (fun h => disjoint_left.mp T.meetAB ((hPB w h (T.mem_body_of_left hw)) ▸ hw) hb)
      · rw [disjoint_left]
        intro w hw hmem
        exact (show w ∈ B.verts ∪ P.verts from hmem).elim
          (fun h => disjoint_left.mp T.meetCB hw (hBV h))
          (fun h => disjoint_left.mp T.meetCB ((hPB w h (T.mem_body_of_right hw)) ▸ hw) hb)
      · rw [disjoint_left]
        intro w hw hJ
        exact (show w ∈ B.verts ∪ P.verts from hw).elim
          (fun h => hyB ((T.meetBJ w (hBV h) hJ) ▸ h))
          (fun h => huy (T.meetBJ u hb ((hPB w h (T.mem_body_of_join hJ)) ▸ hJ)))
      · intro w hw hL
        exact (show w ∈ B.verts ∪ P.verts from hw).elim
          (fun h => (hyB ((T.meetBL w (hBV h) hL) ▸ h)).elim) (fun h => hPL w h hL)
      · intro w hw hwF
        exact (show w ∈ B.verts ∪ P.verts from hw).elim
          (fun h => Or.inl ((T.cleanB w (hBV h) hwF).resolve_right (fun e => hyF (e ▸ hwF))))
          (fun h => Or.inr ((hPF w h hwF).resolve_left (fun e => huF (e ▸ hwF))))
    · exact T.shortened_leg_of_join_attachment P hj hyF huy hv hvy hPB hPL hPF
  · refine T.shortened_leg_of_new_stem P hab hbc hyF hv hvy ?_ ?_ ?_ hPL hPF
    · rw [disjoint_left]
      intro w hw hP
      have he := hPB w hP (T.mem_body_of_left hw)
      have hF : r b ∈ F := hrF (mem_range_self b)
      exact hab.ne (hr (he.symm.trans (T.cleanA w hw (he.symm ▸ hF)))).symm
    · rw [disjoint_left]
      intro w hw hP
      have he := hPB w hP (T.mem_body_of_right hw)
      have hF : r b ∈ F := hrF (mem_range_self b)
      exact hbc.ne (hr (he.symm.trans (T.cleanC w hw (he.symm ▸ hF))))
    · rw [disjoint_left]
      intro w hw hJ
      have he := hPB w hw (T.mem_body_of_join hJ)
      have hF : r b ∈ F := hrF (mem_range_self b)
      exact hyF ((T.cleanJ w hJ (he.symm ▸ hF)) ▸ (he.symm ▸ hF))


/-- The two paths of a three-contact cross and their joining path
form a tripod. The leg is the suffix of the rail-to-frame path. -/
theorem exists_of_cross_paths {a b c : Fin n} (hab : a < b) (hbc : b < c)
    {x : V} (P : TripodPath G (r a) (r c)) (Q : TripodPath G (r b) z)
    (J : TripodPath G x y) (hx : x ∈ V(P.val)) (hy : y ∈ V(Q.val))
    (hxF : x ∉ F) (hyb : y ≠ r b)
    (hPQ : Disjoint V(P.val) V(Q.val))
    (hPJ : ∀ w ∈ V(P.val), w ∈ V(J.val) → w = x)
    (hQJ : ∀ w ∈ V(Q.val), w ∈ V(J.val) → w = y)
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = r a ∨ w = r c)
    (hQF : ∀ w ∈ V(Q.val), w ∈ F → w = r b ∨ w = z)
    (hJF : ∀ w ∈ V(J.val), w ∈ F → w = y) :
    ∃ L : TripodPath G y z, Nonempty (FrameTripod G F r y z L) ∧ (y ∈ F → y = z) := by
  obtain ⟨A,C,hAC,hACmeet⟩ := P.split hx
  obtain ⟨B,L,hBL,hBLmeet⟩ := Q.split hy
  have hAP : A.verts ⊆ P.verts := hAC ▸ subset_union_left
  have hCP : C.verts ⊆ P.verts := hAC ▸ subset_union_right
  have hBQ : B.verts ⊆ Q.verts := hBL ▸ subset_union_left
  have hLQ : L.verts ⊆ Q.verts := hBL ▸ subset_union_right
  have hxne : x ≠ y := fun e => disjoint_left.mp hPQ hx (e.symm ▸ hy)
  have hY : y ∈ F → y = z := fun h => (hQF _ hy h).resolve_left hyb
  refine ⟨L, ⟨{
    a := a, b := b, c := c, ab := hab, bc := hbc, x := x, x_off := hxF, x_ne := hxne
    A := A, C := C.reverse, B := B, J := J
    cleanA := ?_, cleanC := ?_, cleanB := ?_, cleanJ := hJF, cleanL := ?_
    meetAC := hACmeet, meetAB := hPQ.mono hAP hBQ, meetCB := hPQ.mono hCP hBQ
    meetAJ := fun w hw hJ => hPJ w (hAP hw) hJ, meetCJ := fun w hw hJ => hPJ w (hCP hw) hJ
    meetBJ := fun w hw hJ => hQJ w (hBQ hw) hJ,
    meetAL := hPQ.mono hAP hLQ, meetCL := hPQ.mono hCP hLQ
    meetBL := hBLmeet, meetJL := fun w hw hL => hQJ w (hLQ hL) hw }⟩, hY⟩
  · intro w hw hF
    exact (hPF w (hAP hw) hF).resolve_right (fun h =>
      hxF ((hACmeet w hw (h ▸ C.right_mem)) ▸ hF))
  · intro w hw hF
    exact (hPF w (hCP hw) hF).resolve_left (fun h =>
      hxF ((hACmeet w (h ▸ A.left_mem) hw) ▸ hF))
  · intro w hw hF
    exact (hQF w (hBQ hw) hF).imp_right (fun h : w = z => hBLmeet w hw (h ▸ L.right_mem))
  · intro w hw hF
    exact (hQF w (hLQ hw) hF).imp_left (fun h : w = r b => hBLmeet w (h ▸ B.left_mem) hw)

/-- A trunk and two side paths of a tunnel under the rail, with the
two points where the side paths attach strictly inside its interval. -/
structure Tunnel (G : Graph V E) (F : Set V) {n : ℕ} (r : Fin n → V) (z v : V) where
  a : Fin n
  b : Fin n
  t : Fin n
  c : Fin n
  ab : a < b
  bc : b < c
  at' : a < t
  tc : t < c
  trunk : TripodPath G (r a) (r c)
  firstLeg : TripodPath G (r b) z
  secondLeg : TripodPath G (r t) v
  cleanTrunk : ∀ w ∈ V(trunk.val), w ∈ F → w = r a ∨ w = r c
  cleanFirst : ∀ w ∈ V(firstLeg.val), w ∈ F → w = r b ∨ w = z
  cleanSecond : ∀ w ∈ V(secondLeg.val), w ∈ F → w = r t ∨ w = v
  trunkFirst : Disjoint V(trunk.val) V(firstLeg.val)
  trunkSecond : Disjoint V(trunk.val) V(secondLeg.val)
  legMeet : ∀ w ∈ V(firstLeg.val), w ∈ V(secondLeg.val) → w = r t

/-- A clean side path from a sheltered rail vertex supplies the second
leg of a tunnel whose trunk is the tripod chord. -/
theorem tunnel_of_sheltered_attachment (T : FrameTripod G F r y z L)
    (hr : Function.Injective r) (hrF : range r ⊆ F)
    (hyF : y ∈ F → y = z) {t : Fin n} {v : V} (P : TripodPath G (r t) v)
    (hat : T.a < t) (htc : t < T.c)
    (hPB : ∀ w ∈ V(P.val), w ∈ T.body → w = r t)
    (hPL : Disjoint V(P.val) V(L.val))
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = r t ∨ w = v) :
    Nonempty (Tunnel G F r z v) := by
  have htrunk : ∀ w ∈ T.A.verts, w ∈ T.C.reverse.verts → w = T.x := T.meetAC
  refine ⟨{
    a := T.a, b := T.b, t := t, c := T.c
    ab := T.ab, bc := T.bc, at' := hat, tc := htc
    trunk := T.A.append T.C.reverse htrunk, firstLeg := T.B.append L T.meetBL, secondLeg := P
    cleanTrunk := ?_, cleanFirst := ?_, cleanSecond := hPF
    trunkFirst := ?_, trunkSecond := ?_, legMeet := ?_ }⟩
  · intro w hw hF
    exact (show w ∈ T.A.verts ∪ T.C.verts from hw).elim
      (fun h => Or.inl (T.cleanA w h hF)) (fun h => Or.inr (T.cleanC w h hF))
  · intro w hw hF
    rcases (show w ∈ T.B.verts ∪ L.verts from hw) with hB | hL
    · exact (T.cleanB w hB hF).imp_right (fun e => e.trans (hyF (e ▸ hF)))
    · exact Or.inr ((T.cleanL w hL hF).elim (fun e => e.trans (hyF (e ▸ hF))) id)
  · exact (T.meetAB.union_right T.meetAL).union_left (T.meetCB.union_right T.meetCL)
  · rw [disjoint_left]
    intro w hw hP
    rcases (show w ∈ T.A.verts ∪ T.C.verts from hw) with hA | hC
    · have e := hPB w hP (T.mem_body_of_left hA)
      exact hat.ne (hr (e.symm.trans (T.cleanA w hA (e.symm ▸ hrF (mem_range_self t))))).symm
    · have e := hPB w hP (T.mem_body_of_right hC)
      exact htc.ne (hr (e.symm.trans (T.cleanC w hC (e.symm ▸ hrF (mem_range_self t)))))
  · intro w hw hP
    exact (show w ∈ T.B.verts ∪ L.verts from hw).elim
      (fun h => hPB w hP (T.mem_body_of_stem h)) (fun h => (disjoint_left.mp hPL hP h).elim)


private theorem enlarged_of_left_wing (T : FrameTripod G F r y z L)
    {u : V} {d : Fin n} (P : TripodPath G u (r d))
    (hda : d < T.a) (hu : u ∈ T.A.verts) (huF : u ∉ F)
    (hPB : ∀ w ∈ P.verts, w ∈ T.body → w = u)
    (hPL : Disjoint P.verts L.verts)
    (hPF : ∀ w ∈ P.verts, w ∈ F → w = r d) :
    ∃ Q : FrameTripod G F r y z L, Q.a = d ∧ Q.c = T.c := by
  obtain ⟨A,D,hAD,hADmeet⟩ := T.A.split hu
  have hDV : D.verts ⊆ T.A.verts := hAD ▸ subset_union_right
  have hPD : ∀ w ∈ P.reverse.verts, w ∈ D.verts → w = u :=
    fun w hw hd => hPB w hw (T.mem_body_of_left (hDV hd))
  refine ⟨{
    a := d, b := T.b, c := T.c, ab := hda.trans T.ab, bc := T.bc
    x := T.x, x_off := T.x_off, x_ne := T.x_ne
    A := P.reverse.append D hPD, B := T.B, C := T.C, J := T.J
    cleanA := ?_, cleanB := T.cleanB, cleanC := T.cleanC, cleanJ := T.cleanJ, cleanL := T.cleanL
    meetAC := ?_, meetAB := ?_, meetCB := T.meetCB, meetAJ := ?_, meetCJ := T.meetCJ, meetBJ := T.meetBJ
    meetAL := hPL.union_left (T.meetAL.mono_left hDV), meetCL := T.meetCL,
    meetBL := T.meetBL, meetJL := T.meetJL }, rfl, rfl⟩
  · intro w hw hF
    rcases (show w ∈ P.verts ∪ D.verts from hw) with hP | hD
    · exact hPF w hP hF
    · have e := T.cleanA w (hDV hD) hF
      exact (huF ((hADmeet w (e ▸ A.left_mem) hD) ▸ hF)).elim
  · intro w hw hC
    rcases (show w ∈ P.verts ∪ D.verts from hw) with hP | hD
    · have e := hPB w hP (T.mem_body_of_right hC)
      exact e.trans (T.meetAC u hu (e ▸ hC))
    · exact T.meetAC w (hDV hD) hC
  · rw [disjoint_left]
    intro w hw hB
    rcases (show w ∈ P.verts ∪ D.verts from hw) with hP | hD
    · exact disjoint_left.mp T.meetAB hu ((hPB w hP (T.mem_body_of_stem hB)) ▸ hB)
    · exact disjoint_left.mp T.meetAB (hDV hD) hB
  · intro w hw hJ
    rcases (show w ∈ P.verts ∪ D.verts from hw) with hP | hD
    · have e := hPB w hP (T.mem_body_of_join hJ)
      exact e.trans (T.meetAJ u hu (e ▸ hJ))
    · exact T.meetAJ w (hDV hD) hJ

private theorem enlarged_of_right_wing (T : FrameTripod G F r y z L)
    {u : V} {d : Fin n} (P : TripodPath G u (r d))
    (hda : d < T.a) (hu : u ∈ T.C.verts) (huF : u ∉ F)
    (hPB : ∀ w ∈ P.verts, w ∈ T.body → w = u)
    (hPL : Disjoint P.verts L.verts)
    (hPF : ∀ w ∈ P.verts, w ∈ F → w = r d) :
    ∃ Q : FrameTripod G F r y z L, Q.a = d ∧ Q.c = T.c := by
  obtain ⟨C,D,hCD,hCDmeet⟩ := T.C.split hu
  have hCV : C.verts ⊆ T.C.verts := hCD ▸ subset_union_left
  have hDV : D.verts ⊆ T.C.verts := hCD ▸ subset_union_right
  have hDJ : ∀ w ∈ D.verts, w ∈ T.J.verts → w = T.x := fun w hw hJ => T.meetCJ w (hDV hw) hJ
  refine ⟨{
    a := d, b := T.b, c := T.c, ab := hda.trans T.ab, bc := T.bc
    x := u, x_off := huF, x_ne := fun e => disjoint_left.mp T.meetCL hu (e.symm ▸ L.left_mem)
    A := P.reverse, C := C, B := T.B, J := D.append T.J hDJ
    cleanA := hPF, cleanC := fun w hw hF => T.cleanC w (hCV hw) hF,
    cleanB := T.cleanB, cleanJ := ?_, cleanL := T.cleanL
    meetAC := fun w hw hC => hPB w hw (T.mem_body_of_right (hCV hC)),
    meetAB := ?_, meetCB := T.meetCB.mono_left hCV, meetAJ := ?_, meetCJ := ?_, meetBJ := ?_
    meetAL := hPL, meetCL := T.meetCL.mono_left hCV, meetBL := T.meetBL, meetJL := ?_ }, rfl, rfl⟩
  · intro w hw hF
    rcases (show w ∈ D.verts ∪ T.J.verts from hw) with hD | hJ
    · have e := T.cleanC w (hDV hD) hF
      exact (huF ((hCDmeet w (e ▸ C.left_mem) hD) ▸ hF)).elim
    · exact T.cleanJ w hJ hF
  · rw [disjoint_left]
    intro w hP hB
    exact disjoint_left.mp T.meetCB hu ((hPB w hP (T.mem_body_of_stem hB)) ▸ hB)
  · intro w hw hJ
    exact (show w ∈ D.verts ∪ T.J.verts from hJ).elim
      (fun h => hPB w hw (T.mem_body_of_right (hDV h))) (fun h => hPB w hw (T.mem_body_of_join h))
  · intro w hw hJ
    rcases (show w ∈ D.verts ∪ T.J.verts from hJ) with hD | hJ
    · exact hCDmeet w hw hD
    · exact hCDmeet w hw ((T.meetCJ w (hCV hw) hJ).symm ▸ D.right_mem)
  · intro w hw hJ
    exact (show w ∈ D.verts ∪ T.J.verts from hJ).elim
      (fun h => (disjoint_left.mp T.meetCB (hDV h) hw).elim) (T.meetBJ w hw)
  · intro w hJ hw
    exact (show w ∈ D.verts ∪ T.J.verts from hJ).elim
      (fun h => (disjoint_left.mp T.meetCL (hDV h) hw).elim) (fun h => T.meetJL w h hw)

private theorem enlarged_of_join (T : FrameTripod G F r y z L)
    {u : V} {d : Fin n} (P : TripodPath G u (r d))
    (hda : d < T.a) (hu : u ∈ T.J.verts) (huF : u ∉ F) (huy : u ≠ y)
    (hPB : ∀ w ∈ P.verts, w ∈ T.body → w = u)
    (hPL : Disjoint P.verts L.verts)
    (hPF : ∀ w ∈ P.verts, w ∈ F → w = r d) :
    ∃ Q : FrameTripod G F r y z L, Q.a = d ∧ Q.c = T.c := by
  obtain ⟨J,D,hJD,hJDmeet⟩ := T.J.split hu
  have hJV : J.verts ⊆ T.J.verts := hJD ▸ subset_union_left
  have hDV : D.verts ⊆ T.J.verts := hJD ▸ subset_union_right
  have hCJ : ∀ w ∈ T.C.verts, w ∈ J.verts → w = T.x := fun w hw hJ => T.meetCJ w hw (hJV hJ)
  have hyJ : y ∉ J.verts := fun h => huy (hJDmeet y h D.right_mem).symm
  refine ⟨{
    a := d, b := T.b, c := T.c, ab := hda.trans T.ab, bc := T.bc
    x := u, x_off := huF, x_ne := huy
    A := P.reverse, C := T.C.append J hCJ, B := T.B, J := D
    cleanA := hPF, cleanC := ?_, cleanB := T.cleanB, cleanJ := fun w hw hF => T.cleanJ w (hDV hw) hF,
    cleanL := T.cleanL
    meetAC := ?_, meetAB := ?_, meetCB := ?_, meetAJ := fun w hw hD => hPB w hw (T.mem_body_of_join (hDV hD)),
    meetCJ := ?_, meetBJ := fun w hw hD => T.meetBJ w hw (hDV hD)
    meetAL := hPL, meetCL := ?_, meetBL := T.meetBL, meetJL := fun w hw hL => T.meetJL w (hDV hw) hL },
    rfl, rfl⟩
  · intro w hw hF
    rcases (show w ∈ T.C.verts ∪ J.verts from hw) with hC | hJ
    · exact T.cleanC w hC hF
    · exact (hyJ ((T.cleanJ w (hJV hJ) hF) ▸ hJ)).elim
  · intro w hw hC
    exact (show w ∈ T.C.verts ∪ J.verts from hC).elim
      (fun h => hPB w hw (T.mem_body_of_right h))
      (fun h => hPB w hw (T.mem_body_of_join (hJV h)))
  · rw [disjoint_left]
    intro w hP hB
    exact huy (T.meetBJ u ((hPB w hP (T.mem_body_of_stem hB)) ▸ hB) hu)
  · rw [disjoint_left]
    intro w hC hB
    exact (show w ∈ T.C.verts ∪ J.verts from hC).elim
      (fun h => disjoint_left.mp T.meetCB h hB)
      (fun h => hyJ ((T.meetBJ w hB (hJV h)) ▸ h))
  · intro w hC hD
    rcases (show w ∈ T.C.verts ∪ J.verts from hC) with hC | hJ
    · exact hJDmeet w ((T.meetCJ w hC (hDV hD)).symm ▸ J.left_mem) hD
    · exact hJDmeet w hJ hD
  · rw [disjoint_left]
    intro w hC hL
    exact (show w ∈ T.C.verts ∪ J.verts from hC).elim (fun h => disjoint_left.mp T.meetCL h hL)
      (fun h => hyJ ((T.meetJL w (hJV h) hL) ▸ h))

private theorem enlarged_of_stem (T : FrameTripod G F r y z L)
    {u : V} {d : Fin n} (P : TripodPath G u (r d))
    (hda : d < T.a) (hu : u ∈ T.B.verts) (huF : u ∉ F) (huy : u ≠ y)
    (hPB : ∀ w ∈ P.verts, w ∈ T.body → w = u)
    (hPL : Disjoint P.verts L.verts)
    (hPF : ∀ w ∈ P.verts, w ∈ F → w = r d) :
    ∃ Q : FrameTripod G F r y z L, Q.a = d ∧ Q.c = T.b := by
  obtain ⟨B,D,hBD,hBDmeet⟩ := T.B.split hu
  have hBV : B.verts ⊆ T.B.verts := hBD ▸ subset_union_left
  have hDV : D.verts ⊆ T.B.verts := hBD ▸ subset_union_right
  have hyB : y ∉ B.verts := fun h => huy (hBDmeet y h D.right_mem).symm
  refine ⟨{
    a := d, b := T.a, c := T.b, ab := hda, bc := T.ab
    x := u, x_off := huF, x_ne := huy
    A := P.reverse, C := B, B := T.A.append T.J T.meetAJ, J := D
    cleanA := hPF, cleanC := ?_, cleanB := ?_, cleanJ := ?_, cleanL := T.cleanL
    meetAC := fun w hw hB => hPB w hw (T.mem_body_of_stem (hBV hB)),
    meetAB := ?_, meetCB := ?_, meetAJ := fun w hw hD => hPB w hw (T.mem_body_of_stem (hDV hD)),
    meetCJ := hBDmeet, meetBJ := ?_
    meetAL := hPL, meetCL := ?_, meetBL := ?_, meetJL := fun w hw hL => T.meetBL w (hDV hw) hL }, rfl, rfl⟩
  · intro w hw hF
    exact (T.cleanB w (hBV hw) hF).resolve_right (fun e => hyB (e ▸ hw))
  · intro w hw hF
    exact (show w ∈ T.A.verts ∪ T.J.verts from hw).elim (fun h => Or.inl (T.cleanA w h hF))
      (fun h => Or.inr (T.cleanJ w h hF))
  · intro w hw hF
    exact (T.cleanB w (hDV hw) hF).resolve_left (fun e =>
      huF ((hBDmeet w (e ▸ B.left_mem) hw) ▸ hF))
  · rw [disjoint_left]
    intro w hP hA
    rcases (show w ∈ T.A.verts ∪ T.J.verts from hA) with hA | hJ
    · exact disjoint_left.mp T.meetAB ((hPB w hP (T.mem_body_of_left hA)) ▸ hA) hu
    · exact huy (T.meetBJ u hu ((hPB w hP (T.mem_body_of_join hJ)) ▸ hJ))
  · rw [disjoint_left]
    intro w hB hA
    exact (show w ∈ T.A.verts ∪ T.J.verts from hA).elim
      (fun h => disjoint_left.mp T.meetAB h (hBV hB))
      (fun h => hyB ((T.meetBJ w (hBV hB) h) ▸ hB))
  · intro w hA hD
    exact (show w ∈ T.A.verts ∪ T.J.verts from hA).elim
      (fun h => (disjoint_left.mp T.meetAB h (hDV hD)).elim)
      (fun h => T.meetBJ w (hDV hD) h)
  · exact disjoint_left.mpr fun w hw hL => hyB ((T.meetBL w (hBV hw) hL) ▸ hw)
  · intro w hA hL
    exact (show w ∈ T.A.verts ∪ T.J.verts from hA).elim
      (fun h => (disjoint_left.mp T.meetAL h hL).elim) (fun h => T.meetJL w h hL)

/-- A path from the off-frame tripod body to a rail vertex strictly
before the chord extends the sheltered interval. The new tripod keeps
the exact same leg and shelters the former first chord end. -/
theorem enlarged_of_attachment_before (T : FrameTripod G F r y z L)
    {u : V} {d : Fin n} (P : TripodPath G u (r d))
    (hda : d < T.a) (hu : u ∈ T.body) (huF : u ∉ F)
    (hPB : ∀ w ∈ V(P.val), w ∈ T.body → w = u)
    (hPL : Disjoint V(P.val) V(L.val))
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = r d) :
    ∃ Q : FrameTripod G F r y z L, Q.a = d ∧ T.b ≤ Q.c := by
  have huy : u ≠ y := fun e => disjoint_left.mp hPL P.left_mem (e.symm ▸ L.left_mem)
  rcases T.body_mem_iff.mp hu with hA | hC | hB | hJ
  · obtain ⟨Q,hQa,hQc⟩ := T.enlarged_of_left_wing P hda hA huF hPB hPL hPF
    exact ⟨Q,hQa,hQc.symm ▸ T.bc.le⟩
  · obtain ⟨Q,hQa,hQc⟩ := T.enlarged_of_right_wing P hda hC huF hPB hPL hPF
    exact ⟨Q,hQa,hQc.symm ▸ T.bc.le⟩
  · obtain ⟨Q,hQa,hQc⟩ := T.enlarged_of_stem P hda hB huF huy hPB hPL hPF
    exact ⟨Q,hQa,hQc.symm ▸ le_rfl⟩
  · obtain ⟨Q,hQa,hQc⟩ := T.enlarged_of_join P hda hJ huF huy hPB hPL hPF
    exact ⟨Q,hQa,hQc.symm ▸ T.bc.le⟩

/-- A path to the rail strictly after the chord gives the reversed
interval enlargement with the same leg. -/
theorem enlarged_of_attachment_after (T : FrameTripod G F r y z L)
    {u : V} {d : Fin n} (P : TripodPath G u (r d))
    (hcd : T.c < d) (hu : u ∈ T.body) (huF : u ∉ F)
    (hPB : ∀ w ∈ V(P.val), w ∈ T.body → w = u)
    (hPL : Disjoint V(P.val) V(L.val))
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = r d) :
    ∃ Q : FrameTripod G F r y z L, Q.c = d ∧ Q.a ≤ T.b := by
  let P' : TripodPath G u ((fun i => r i.rev) d.rev) := ⟨P.val, by simpa using P.property⟩
  have hd : d.rev < T.reverse.a := Fin.rev_lt_rev.mpr hcd
  obtain ⟨Q,hQa,hQc⟩ := T.reverse.enlarged_of_attachment_before P' hd
    (T.body_reverse.symm ▸ hu) huF (fun w hw hb => hPB w (show w ∈ V(P.val) from hw) (T.body_reverse ▸ hb))
    hPL (fun w hw hf => by simpa using hPF w (show w ∈ V(P.val) from hw) hf)
  have hc : Q.reverse.c = d := by simp [reverse, hQa]
  have ha : Q.reverse.a ≤ T.b := by
    change Q.c.rev ≤ T.b
    have h := Fin.rev_le_rev.mpr hQc
    change Q.c.rev ≤ T.b.rev.rev at h
    simpa only [Fin.rev_rev] using h
  have h : ∃ U : FrameTripod G F (fun i => r i.rev.rev) y z L, U.c = d ∧ U.a ≤ T.b :=
    ⟨Q.reverse, hc, ha⟩
  have he : (fun i : Fin n => r i.rev.rev) = r := funext (fun i => congrArg r (Fin.rev_rev i))
  rwa [he] at h


/-- A frame-clean chord between a sheltered rail vertex and an earlier
rail vertex extends the sheltered interval if it reaches the first
vertex of the fixed leg through a clean joining path. -/
theorem enlarged_of_new_chord_before (T : FrameTripod G F r y z L)
    (hr : Function.Injective r) (hrF : range r ⊆ F) {u : V} {d t : Fin n}
    (P : TripodPath G (r d) (r t)) (W : TripodPath G u y)
    (hda : d < T.a) (hat : T.a < t) (hu : u ∈ V(P.val)) (huF : u ∉ F)
    (hPB : ∀ w ∈ V(P.val), w ∈ T.body → w = r t)
    (hPL : Disjoint V(P.val) V(L.val))
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = r d ∨ w = r t)
    (hWP : ∀ w ∈ V(W.val), w ∈ V(P.val) → w = u)
    (hWB : ∀ w ∈ V(W.val), w ∈ T.body → w = y)
    (hWL : ∀ w ∈ V(W.val), w ∈ V(L.val) → w = y)
    (hWF : ∀ w ∈ V(W.val), w ∈ F → w = y) :
    ∃ Q : FrameTripod G F r y z L, Q.a = d ∧ Q.c = t := by
  obtain ⟨A,C,hAC,hACmeet⟩ := P.split hu
  have hAP : A.verts ⊆ P.verts := hAC ▸ subset_union_left
  have hCP : C.verts ⊆ P.verts := hAC ▸ subset_union_right
  have hB : Disjoint P.verts (T.A.append T.J T.meetAJ).verts := by
    rw [disjoint_left]
    intro w hw h
    have hd (hb : w ∈ T.body) : w = r t := hPB w hw hb
    rcases (show w ∈ T.A.verts ∪ T.J.verts from h) with hA | hJ
    · have e := hd (T.mem_body_of_left hA)
      exact hat.ne (hr ((T.cleanA w hA (e.symm ▸ hrF (mem_range_self t))).symm.trans e))
    · have e := hd (T.mem_body_of_join hJ)
      have hy := T.cleanJ w hJ (e.symm ▸ hrF (mem_range_self t))
      exact disjoint_left.mp hPL hw (hy.symm ▸ L.left_mem)
  refine ⟨{
    a := d, b := T.a, c := t, ab := hda, bc := hat
    x := u, x_off := huF, x_ne := fun e => disjoint_left.mp hPL hu (e.symm ▸ L.left_mem)
    A := A, C := C.reverse, B := T.A.append T.J T.meetAJ, J := W
    cleanA := ?_, cleanC := ?_, cleanB := ?_, cleanJ := hWF, cleanL := T.cleanL
    meetAC := hACmeet, meetAB := hB.mono_left hAP, meetCB := hB.mono_left hCP
    meetAJ := fun w hw hW => hWP w hW (hAP hw), meetCJ := fun w hw hW => hWP w hW (hCP hw)
    meetBJ := ?_, meetAL := hPL.mono_left hAP, meetCL := hPL.mono_left hCP, meetBL := ?_, meetJL := hWL },
    rfl, rfl⟩
  · intro w hw hF
    exact (hPF w (hAP hw) hF).resolve_right (fun e => huF ((hACmeet w hw (e ▸ C.right_mem)) ▸ hF))
  · intro w hw hF
    exact (hPF w (hCP hw) hF).resolve_left (fun e => huF ((hACmeet w (e ▸ A.left_mem) hw) ▸ hF))
  · intro w hw hF
    exact (show w ∈ T.A.verts ∪ T.J.verts from hw).elim
      (fun h => Or.inl (T.cleanA w h hF)) (fun h => Or.inr (T.cleanJ w h hF))
  · intro w hw hW
    exact (show w ∈ T.A.verts ∪ T.J.verts from hw).elim
      (fun h => hWB w hW (T.mem_body_of_left h)) (fun h => hWB w hW (T.mem_body_of_join h))
  · intro w hw hL
    exact (show w ∈ T.A.verts ∪ T.J.verts from hw).elim
      (fun h => (disjoint_left.mp T.meetAL h hL).elim) (fun h => T.meetJL w h hL)

/-- The same interval enlargement for a new chord ending later on the rail. -/
theorem enlarged_of_new_chord_after (T : FrameTripod G F r y z L)
    (hr : Function.Injective r) (hrF : range r ⊆ F) {u : V} {d t : Fin n}
    (P : TripodPath G (r d) (r t)) (W : TripodPath G u y)
    (hcd : T.c < d) (htc : t < T.c) (hu : u ∈ V(P.val)) (huF : u ∉ F)
    (hPB : ∀ w ∈ V(P.val), w ∈ T.body → w = r t)
    (hPL : Disjoint V(P.val) V(L.val))
    (hPF : ∀ w ∈ V(P.val), w ∈ F → w = r d ∨ w = r t)
    (hWP : ∀ w ∈ V(W.val), w ∈ V(P.val) → w = u)
    (hWB : ∀ w ∈ V(W.val), w ∈ T.body → w = y)
    (hWL : ∀ w ∈ V(W.val), w ∈ V(L.val) → w = y)
    (hWF : ∀ w ∈ V(W.val), w ∈ F → w = y) :
    ∃ Q : FrameTripod G F r y z L, Q.c = d ∧ Q.a = t := by
  let P' : TripodPath G ((fun i => r i.rev) d.rev) ((fun i => r i.rev) t.rev) :=
    ⟨P.val, by simpa using P.property⟩
  have hrr : Function.Injective (fun i : Fin n => r i.rev) := fun a b h => Fin.rev_injective (hr h)
  have hrF' : range (fun i : Fin n => r i.rev) ⊆ F := by
    rintro _ ⟨i,rfl⟩
    exact hrF (mem_range_self i.rev)
  obtain ⟨Q,hQa,hQc⟩ := T.reverse.enlarged_of_new_chord_before hrr hrF' P' W
    (Fin.rev_lt_rev.mpr hcd) (Fin.rev_lt_rev.mpr htc) hu huF
    (fun w hw hb => by simpa using hPB w (show w ∈ V(P.val) from hw) (T.body_reverse ▸ hb)) hPL
    (fun w hw hF => by simpa using hPF w (show w ∈ V(P.val) from hw) hF)
    hWP (fun w hw hb => hWB w hw (T.body_reverse ▸ hb)) hWL hWF
  have h : ∃ U : FrameTripod G F (fun i => r i.rev.rev) y z L, U.c = d ∧ U.a = t :=
    ⟨Q.reverse, by simp [reverse,hQa], by simp [reverse,hQc]⟩
  have he : (fun i : Fin n => r i.rev.rev) = r := funext (fun i => congrArg r (Fin.rev_rev i))
  rwa [he] at h




end FrameTripod

namespace TripodPath

private theorem exists_walk {s t : V} (P : TripodPath G s t) :
    ∃ W : GraphWalk G s t, ∀ w ∈ W.support, w ∈ P.verts := by
  obtain ⟨hP,U,_,hV,_⟩ := P.property
  obtain ⟨W,hW,_⟩ := exists_walk_up_of_le hP U
  exact ⟨W,fun w hw => show w ∈ V(P.val) from hV.symm ▸ (show w ∈ {v | v ∈ U.support} from hW ▸ hw)⟩

private theorem eq_of_mem_closed {u v : V} (P : TripodPath G u u)
    (hv : v ∈ P.verts) : v = u := by
  obtain ⟨_,W,hW,hV,_⟩ := P.property
  have hvW : v ∈ W.support := show v ∈ {w | w ∈ W.support} from hV ▸ hv
  cases W with
  | nil _ => simpa using hvW
  | cons _ W => exact ((List.nodup_cons.mp hW).1 W.end_mem_support).elim

private theorem interior_of_not_adj {u v : V} (P : TripodPath G u v)
    (huv : u ≠ v) (ha : ¬ G.Adj u v) :
    ∃ w ∈ P.verts, w ≠ u ∧ w ≠ v := by
  obtain ⟨hP,W,hW,hV,_⟩ := P.property
  have interior {a c : V} (U : GraphWalk P.val a c) (hU : U.IsSimple)
      (hne : a ≠ c) (hn : ¬ P.val.Adj a c) : ∃ x ∈ U.support, x ≠ a ∧ x ≠ c := by
    cases U with
    | nil _ => exact (hne rfl).elim
    | cons he U =>
      rename_i x e
      exact ⟨x,List.mem_cons_of_mem _ U.start_mem_support,
        fun h => (List.nodup_cons.mp hU).1 (h ▸ U.start_mem_support), fun h => hn ⟨e,h ▸ he⟩⟩
  obtain ⟨x,hx,hxa,hxc⟩ := interior W hW huv (fun ⟨e,he⟩ => ha ⟨e,he.mono hP⟩)
  exact ⟨x,(show x ∈ V(P.val) from hV.symm ▸ (show x ∈ {w | w ∈ W.support} from hx)),hxa,hxc⟩

end TripodPath

namespace FrameTripod

variable {F : Set V} {n : ℕ} {r : Fin n → V} {y z : V} {L : TripodPath G y z}

private def Sheltered (L : TripodPath G y z) (i : Fin n) : Prop :=
  ∃ T : FrameTripod G F r y z L, T.a < i ∧ i < T.c

private theorem sheltered_interval (T : FrameTripod G F r y z L) :
    ∃ p q : Fin n, p < T.b ∧ T.b < q ∧
      ¬ Sheltered (F := F) (r := r) L p ∧ ¬ Sheltered (F := F) (r := r) L q ∧
      ∀ i, p < i → i < q → Sheltered (F := F) (r := r) L i := by
  classical
  let first : Fin n := ⟨0, by have := T.b.isLt; omega⟩
  let last : Fin n := ⟨n-1, by have := T.b.isLt; omega⟩
  have hsh : Sheltered (F := F) (r := r) L T.b := ⟨T,T.ab,T.bc⟩
  let A := Finset.univ.filter fun i : Fin n => i ≤ T.b ∧ ¬ Sheltered (F := F) (r := r) L i
  let B := Finset.univ.filter fun i : Fin n => T.b ≤ i ∧ ¬ Sheltered (F := F) (r := r) L i
  have hA : A.Nonempty := by
    refine ⟨first,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · change 0 ≤ T.b.val
      omega
    · intro ⟨U,hU,_⟩
      have h : U.a.val < 0 := hU
      omega
  have hB : B.Nonempty := by
    refine ⟨last,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · change T.b.val ≤ n - 1
      have := T.b.isLt
      omega
    · intro ⟨U,_,hU⟩
      have h : n - 1 < U.c.val := hU
      have := U.c.isLt
      omega
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image A id hA
  obtain ⟨q,hq,hmin⟩ := Finset.exists_min_image B id hB
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  refine ⟨p,q,lt_of_le_of_ne hp'.1 (fun e => hp'.2 (e.symm ▸ hsh)),
    lt_of_le_of_ne hq'.1 (fun e => hq'.2 (e ▸ hsh)),hp'.2,hq'.2,?_⟩
  intro i hpi hiq
  by_contra hi
  rcases le_total i T.b with h | h
  · exact hpi.not_ge (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hi⟩))
  · exact hiq.not_ge (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hi⟩))

/-- An exit from the sheltered part of a tripod reaches a second
frame vertex outside the rail. Its initial vertex is either on the
off-frame body or strictly between the chord ends on the rail. -/
structure Escape (T : FrameTripod G F r y z L) where
  u : V
  v : V
  path : TripodPath G u v
  source : (u ∈ T.body ∧ u ∉ F) ∨ ∃ t, T.a < t ∧ t < T.c ∧ u = r t
  target : v ∈ F \ range r
  bodyMeet : ∀ w ∈ V(path.val), w ∈ T.body → w = u
  legDisjoint : Disjoint V(path.val) V(L.val)
  clean : ∀ w ∈ V(path.val), w ∈ F → w = u ∨ w = v

private theorem no_escape_of_minimum {S : Society V E} {F : Set V} {n : ℕ} {r : Fin n → V}
    {y z : V} {L : TripodPath S.G y z} (T : FrameTripod S.G F r y z L)
    (hconn : S.IsKConnected 4) (hr : Function.Injective r) (hrF : range r ⊆ F)
    (hFG : F ⊆ V(S.G)) (hbar : S.Ω.bar ⊆ F)
    (hbarRail : ∀ i, r i ∈ S.Ω.bar → i.val = 0 ∨ i.val + 1 = n)
    (hchord : ∀ i j, S.G.Adj (r i) (r j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (hstable : ∀ x ∈ V(S.G), x ∉ F →
      ∃ a ∈ F \ range r, ∃ W : GraphWalk S.G x a, ∀ w ∈ W.support, w ∈ F → w = a)
    (hyF : y ∈ F → y = z) (hzRail : z ∉ range r)
    (hmin : ∀ v (K : TripodPath S.G v z), V(K.val) ⊂ V(L.val) → (v ∈ F → v = z) →
      IsEmpty (FrameTripod S.G F r v z K))
    (hno : ∀ U : FrameTripod S.G F r y z L, IsEmpty U.Escape) : False := by
  classical
  obtain ⟨p,q,hpb,hbq,hp,hq,hint⟩ := T.sheltered_interval
  let cut : Set V := {r p,r q,y}
  let X : Set V := r '' Ioo p q ∪
    {w | w ∉ F ∧ w ∉ V(L.val) ∧ ∃ U : FrameTripod S.G F r y z L,
      p ≤ U.a ∧ U.c ≤ q ∧ w ∈ U.body}
  let Y : Set V := (F \ r '' Icc p q) ∪ (V(L.val) \ {y})
  have hLr : Disjoint V(L.val) (range r) := disjoint_left.mpr fun w hw hrail =>
    hzRail ((T.cleanL w hw (hrF hrail)).elim (fun e => e.trans (hyF (e ▸ hrF hrail))) id ▸ hrail)
  have hXcut : Disjoint X cut := by
    rw [disjoint_left]
    rintro w (⟨i,hi,rfl⟩ | ⟨hwF,hwL,_⟩) hw
    · rcases (show r i = r p ∨ r i = r q ∨ r i = y from by simpa only [cut,mem_insert_iff,mem_singleton_iff] using hw) with e | e | e
      · exact hi.1.ne (hr e).symm
      · exact hi.2.ne (hr e)
      · exact disjoint_left.mp hLr (e.symm ▸ L.left_mem) (mem_range_self i)
    · rcases (show w = r p ∨ w = r q ∨ w = y from by simpa only [cut,mem_insert_iff,mem_singleton_iff] using hw) with rfl | rfl | rfl
      · exact hwF (hrF (mem_range_self p))
      · exact hwF (hrF (mem_range_self q))
      · exact hwL L.left_mem
  have hcutG : cut ⊆ V(S.G) := by
    intro w hw
    rcases (show w = r p ∨ w = r q ∨ w = y from by simpa only [cut,mem_insert_iff,mem_singleton_iff] using hw) with rfl | rfl | rfl
    · exact hFG (hrF (mem_range_self p))
    · exact hFG (hrF (mem_range_self q))
    · exact L.property.le.vertexSet_mono L.left_mem
  have hcutSmall : cut.ncard < 4 := by
    calc
      cut.ncard ≤ ({r q,y} : Set V).ncard + 1 := ncard_insert_le ..
      _ ≤ 3 := by
        have h := ncard_insert_le (r q) ({y} : Set V)
        rw [ncard_singleton] at h
        omega
      _ < 4 := by decide
  have hBody (U : FrameTripod S.G F r y z L) (ha : p ≤ U.a) (hc : U.c ≤ q) : U.body ⊆ X ∪ cut := by
    intro w hw
    have rail {i : Fin n} (hi : i ∈ Icc p q) (e : w = r i) : w ∈ X ∪ cut := by
      by_cases h : i ∈ Ioo p q
      · exact Or.inl (Or.inl ⟨i,h,e.symm⟩)
      · have he : i = p ∨ i = q := by
          rcases eq_or_lt_of_le hi.1 with E | hp' <;> rcases eq_or_lt_of_le hi.2 with E' | hq'
          · exact Or.inl E.symm
          · exact Or.inl E.symm
          · exact Or.inr E'
          · exact (h ⟨hp',hq'⟩).elim
        rcases he with rfl | rfl
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (Or.inl e))
    by_cases hy : w = y
    · exact Or.inr (Or.inr (Or.inr hy))
    by_cases hwF : w ∈ F
    · rcases U.body_mem_iff.mp hw with h | h | h | h
      · exact rail ⟨ha,U.ab.le.trans (U.bc.le.trans hc)⟩ (U.cleanA w h hwF)
      · exact rail ⟨ha.trans (U.ab.le.trans U.bc.le),hc⟩ (U.cleanC w h hwF)
      · exact rail ⟨ha.trans U.ab.le,U.bc.le.trans hc⟩ ((U.cleanB w h hwF).resolve_right hy)
      · exact (hy (U.cleanJ w h hwF)).elim
    · exact Or.inl (Or.inr ⟨hwF,fun h => hy (U.body_inter_leg hw h),U,ha,hc,hw⟩)
  have hChoose (u : V) (hu : u ∈ X) :
      ∃ U : FrameTripod S.G F r y z L, p ≤ U.a ∧ U.c ≤ q ∧
        ((u ∈ U.body ∧ u ∉ F) ∨ ∃ i, U.a < i ∧ i < U.c ∧ u = r i) := by
    rcases hu with ⟨i,hi,rfl⟩ | ⟨huF,_,U,ha,hc,hU⟩
    · obtain ⟨U,hUa,hUc⟩ := hint i hi.1 hi.2
      exact ⟨U,le_of_not_gt (fun h => hp ⟨U,h,hi.1.trans hUc⟩),
        le_of_not_gt (fun h => hq ⟨U,hUa.trans hi.2,h⟩),Or.inr ⟨i,hUa,hUc,rfl⟩⟩
    · exact ⟨U,ha,hc,Or.inl ⟨hU,huF⟩⟩
  have hBarY (w : V) (hw : w ∈ S.Ω.bar) (hcut : w ∉ cut) : w ∈ Y := by
    refine Or.inl ⟨hbar hw,?_⟩
    rintro ⟨i,hi,rfl⟩
    have h := hbarRail i hw
    have hi₁ : p.val ≤ i.val := hi.1
    have hi₂ : i.val ≤ q.val := hi.2
    rcases h with h | h
    · have h' : i = p := Fin.ext (by omega)
      exact hcut (Or.inl (congrArg r h'))
    · have hq := q.isLt
      have h' : i = q := Fin.ext (by omega)
      exact hcut (Or.inr (Or.inl (congrArg r h')))
  have hWpath {u v : V} (W : GraphWalk S.G u v) (hu : u ∈ X) (hv : v ∈ Y)
      (hW : ∀ w ∈ W.support, w ∉ cut) :
      ∃ a ∈ X, ∃ b ∈ Y, ∃ P : TripodPath S.G a b,
        (∀ w ∈ V(P.val), w ∈ W.support) ∧ Disjoint V(P.val) cut ∧
        (∀ w ∈ V(P.val), w ∈ X → w = a) ∧ (∀ w ∈ V(P.val), w ∈ Y → w = b) := by
    obtain ⟨a,ha,b,hb,P,_,hP,hw,hx,hy⟩ := exists_isFromToPathWithEnds_of_walk W hu hv
    exact ⟨a,ha,b,hb,⟨P,hw⟩,hP,disjoint_left.mpr (fun w hw => hW w (hP hw)),
      fun w hw hwX => show w ∈ ({a} : Set V) from hx ▸ ⟨hw,hwX⟩,
      fun w hw hwY => show w ∈ ({b} : Set V) from hy ▸ ⟨hw,hwY⟩⟩
  have hXY {u v : V} (P : TripodPath S.G u v) (hu : u ∈ X) (hv : v ∈ Y)
      (hPC : Disjoint V(P.val) cut)
      (hPX : ∀ w ∈ V(P.val), w ∈ X → w = u) (hPY : ∀ w ∈ V(P.val), w ∈ Y → w = v) :
      ∃ t d, t ∈ Ioo p q ∧ d ∉ Icc p q ∧ u = r t ∧ v = r d ∧ Disjoint V(P.val) V(L.val) ∧
        (∀ w ∈ V(P.val), w ∈ F → w = u ∨ w = v) := by
    obtain ⟨U,ha,hc,hU⟩ := hChoose u hu
    have hPB (w) (hw : w ∈ V(P.val)) (h : w ∈ U.body) : w = u :=
      (hBody U ha hc h).elim (hPX w hw) (fun hg => (disjoint_left.mp hPC hw hg).elim)
    have hPF (w) (hw : w ∈ V(P.val)) (h : w ∈ F) : w = u ∨ w = v := by
      by_cases h' : w ∈ r '' Icc p q
      · obtain ⟨i,hi,hiw⟩ := h'
        by_cases hO : i ∈ Ioo p q
        · exact Or.inl (hPX w hw (Or.inl ⟨i,hO,hiw⟩))
        · have he : i = p ∨ i = q := by
            rcases eq_or_lt_of_le hi.1 with e | e <;> rcases eq_or_lt_of_le hi.2 with e' | e'
            · exact Or.inl e.symm
            · exact Or.inl e.symm
            · exact Or.inr e'
            · exact (hO ⟨e,e'⟩).elim
          exact (disjoint_left.mp hPC hw (he.elim (fun e => Or.inl ((congrArg r e).symm.trans hiw |>.symm))
            (fun e => Or.inr (Or.inl ((congrArg r e).symm.trans hiw |>.symm))))).elim
      · exact Or.inr (hPY w hw (Or.inl ⟨h,h'⟩))
    have hyNot : y ∉ V(P.val) := fun h => disjoint_left.mp hPC h (Or.inr (Or.inr rfl))
    have hLmeet (w) (hw : w ∈ V(P.val)) (h : w ∈ V(L.val)) : w = v :=
      hPY w hw (Or.inr ⟨h,fun e => hyNot (e ▸ hw)⟩)
    have hvL : v ∉ V(L.val) := by
      intro hL
      have hvy : v ≠ y := fun e => hyNot (e ▸ P.right_mem)
      have huY : u ≠ y := fun e => hyNot (e ▸ P.left_mem)
      have hyOff : y ∉ F := by
        intro hF
        have he := hyF hF
        let closed : TripodPath S.G y y := ⟨L.val,he.symm ▸ L.property⟩
        exact hvy (closed.eq_of_mem_closed hL)
      obtain ⟨K,hK,⟨Q⟩⟩ := U.shortened_leg_of_attachment hr hrF P hyOff huY hL hvy hU hPB hLmeet hPF
      apply (hmin v K hK ?_).false Q
      intro hF
      exact (U.cleanL v hL hF).resolve_left hvy
    have hPL : Disjoint V(P.val) V(L.val) :=
      disjoint_left.mpr fun w hw hL => hvL ((hLmeet w hw hL) ▸ hL)
    have hvF : v ∈ F \ r '' Icc p q := hv.resolve_right (fun h => hvL h.1)
    by_cases hVr : v ∈ range r
    · obtain ⟨d,rfl⟩ := hVr
      have hd : d ∉ Icc p q := fun h => hvF.2 ⟨d,h,rfl⟩
      have huRail : u ∈ r '' Ioo p q := by
        rcases hu with hu | ⟨huF,_,_⟩
        · exact hu
        exfalso
        obtain ⟨huB,_⟩ := hU.resolve_right (fun ⟨i,_,_,e⟩ => huF (e.symm ▸ hrF (mem_range_self i)))
        have hPF' (w) (hw : w ∈ V(P.val)) (h : w ∈ F) : w = r d :=
          (hPF w hw h).resolve_left (fun e => huF (e ▸ h))
        by_cases hd' : d < p
        · obtain ⟨Q,hQa,hQc⟩ := U.enlarged_of_attachment_before P (hd'.trans_le ha) huB huF hPB hPL hPF'
          exact hp ⟨Q,hQa.symm ▸ hd',ha.trans_lt (U.ab.trans_le hQc)⟩
        · have hqd : q < d := lt_of_not_ge (fun h => hd ⟨le_of_not_gt hd',h⟩)
          obtain ⟨Q,hQc,hQa⟩ := U.enlarged_of_attachment_after P (hc.trans_lt hqd) huB huF hPB hPL hPF'
          exact hq ⟨Q,hQa.trans_lt (U.bc.trans_le hc),hQc.symm ▸ hqd⟩
      obtain ⟨t,ht,e⟩ := huRail
      exact ⟨t,d,ht,hd,e.symm,rfl,hPL,hPF⟩
    · exact ((hno U).false ⟨u,v,P,hU,⟨hvF.1,hVr⟩,hPB,hPL,hPF⟩).elim
  have htX : r T.b ∈ X := Or.inl ⟨T.b,⟨hpb,hbq⟩,rfl⟩
  obtain ⟨w,hw,W,hW⟩ := OrderedLinkage.exists_walk_to_boundary hconn hcutG hcutSmall
    (hFG (hrF (mem_range_self T.b))) (disjoint_left.mp hXcut htX)
  obtain ⟨u,hu,v,hv,P,_,hPC,hPX,hPY⟩ := hWpath W htX (hBarY w hw (hW w W.end_mem_support)) hW
  obtain ⟨t,d,ht,hd,rfl,rfl,hPL,hPF⟩ := hXY P hu hv hPC hPX hPY
  have htY : r t ∉ Y := by
    intro h
    exact h.elim (fun h => h.2 ⟨t,⟨ht.1.le,ht.2.le⟩,rfl⟩)
      (fun h => disjoint_left.mp hLr h.1 (mem_range_self t))
  have hdX : r d ∉ X := by
    rintro (⟨i,hi,e⟩ | ⟨h,_,_⟩)
    · have e' := hr e
      exact hd (e' ▸ ⟨hi.1.le,hi.2.le⟩)
    · exact h (hrF (mem_range_self d))
  have hgap : t.val + 1 < d.val ∨ d.val + 1 < t.val := by
    have hpt : p.val < t.val := ht.1
    have htq : t.val < q.val := ht.2
    by_cases hdp : d < p
    · exact Or.inr (by have h : d.val < p.val := hdp; omega)
    · have hqd : q.val < d.val := lt_of_not_ge (fun h => hd ⟨le_of_not_gt hdp,h⟩)
      exact Or.inl (by omega)
  have htd : r t ≠ r d := by
    intro e
    have et := congrArg Fin.val (hr e)
    omega
  have hnAdj : ¬ S.G.Adj (r t) (r d) := fun h => by have := hchord t d h; omega
  obtain ⟨x,hx,hxt,hxd⟩ := P.interior_of_not_adj htd hnAdj
  have hxF : x ∉ F := fun h => (hPF x hx h).elim hxt hxd
  have hxG : x ∈ V(S.G) := P.property.le.vertexSet_mono hx
  have hWalkXY {a b : V} (K : GraphWalk S.G a b) (ha : a ∈ X) (hb : b ∈ Y)
      (hKC : ∀ w ∈ K.support, w ∉ cut) :
      (∃ w ∈ K.support, w ∈ X ∧ w ∈ range r) ∧ (∃ w ∈ K.support, w ∈ Y ∧ w ∈ range r) := by
    obtain ⟨u,hu,v,hv,Q,hQ,hQC,hQX,hQY⟩ := hWpath K ha hb hKC
    obtain ⟨i,j,_,_,rfl,rfl,_,_⟩ := hXY Q hu hv hQC hQX hQY
    exact ⟨⟨r i,hQ _ Q.left_mem,hu,mem_range_self i⟩,⟨r j,hQ _ Q.right_mem,hv,mem_range_self j⟩⟩
  have hPC' (w) (hw : w ∈ V(P.val)) : w ∉ cut := disjoint_left.mp hPC hw
  have hP₁ {b : V} (Q : TripodPath S.G (r t) b) (hQ : Q.verts ⊆ P.verts) (h' : r d ∉ Q.verts)
      {a : V} (K : GraphWalk S.G b a) (ha : a ∈ Y) (hK : ∀ w ∈ K.support, w ∉ cut)
      (hKr : ∀ w ∈ K.support, w ∉ range r) : False := by
    obtain ⟨W,hW⟩ := Q.exists_walk
    obtain ⟨w,hw,hY,hrw⟩ := (hWalkXY (W.append K) hu ha (fun w hw =>
      ((GraphWalk.mem_support_append W K).mp hw).elim
        (fun h => hPC' w (hQ (hW w h))) (hK w))).2
    rcases (GraphWalk.mem_support_append W K).mp hw with hw | hw
    · have h'W := hW w hw
      exact (hPF w (hQ h'W) (hrF hrw)).elim (fun e => htY (e ▸ hY)) (fun e => h' (e ▸ h'W))
    · exact hKr w hw hrw
  have hP₂ {b : V} (Q : TripodPath S.G b (r d)) (hQ : Q.verts ⊆ P.verts) (h' : r t ∉ Q.verts)
      {a : V} (K : GraphWalk S.G a b) (ha : a ∈ X) (hK : ∀ w ∈ K.support, w ∉ cut)
      (hKr : ∀ w ∈ K.support, w ∉ range r) : False := by
    obtain ⟨W,hW⟩ := Q.exists_walk
    obtain ⟨w,hw,hX,hrw⟩ := (hWalkXY (K.append W) ha hv (fun w hw =>
      ((GraphWalk.mem_support_append K W).mp hw).elim (hK w)
        (fun h => hPC' w (hQ (hW w h))))).1
    rcases (GraphWalk.mem_support_append K W).mp hw with hw | hw
    · exact hKr w hw hrw
    · have h'W := hW w hw
      exact (hPF w (hQ h'W) (hrF hrw)).elim (fun e => h' (e ▸ h'W)) (fun e => hdX (e ▸ hX))
  obtain ⟨a,ha,W,hWa⟩ := hstable x hxG hxF
  obtain ⟨K,hK,hKV,_⟩ := exists_isGraphPathWithEnds_of_walk W
  let Q : TripodPath S.G x a := ⟨K,hK⟩
  have hQa (w) (hw : w ∈ Q.verts) (h : w ∈ F) : w = a := hWa w (hKV hw) h
  have hQr (w) (hw : w ∈ Q.verts) : w ∉ range r := fun h => ha.2 ((hQa w hw (hrF h)) ▸ h)
  obtain ⟨P₁,P₂,hP₁₂,hP₁₂meet⟩ := P.split hx
  have hyQ : y ∈ Q.verts := by
    by_contra hn
    obtain ⟨U,hU⟩ := Q.exists_walk
    exact hP₁ P₁ (hP₁₂ ▸ subset_union_left) (fun h => hxd (hP₁₂meet _ h P₂.right_mem).symm)
      U (Or.inl ⟨ha.1,fun ⟨i,_,e⟩ => ha.2 ⟨i,e⟩⟩)
      (fun w hw hcut => by
        rcases (show w = r p ∨ w = r q ∨ w = y from hcut) with rfl | rfl | rfl
        · exact hQr _ (hU _ hw) (mem_range_self p)
        · exact hQr _ (hU _ hw) (mem_range_self q)
        · exact hn (hU _ hw))
      (fun w hw => hQr w (hU w hw))
  obtain ⟨Q₁,Q₂,hQ₁₂,hQ₁₂meet⟩ := Q.split hyQ
  have hQ₁ : Q₁.verts ⊆ Q.verts := hQ₁₂ ▸ subset_union_left
  obtain ⟨y',hy',u',hu',K',hK'Q₁,hK',_,hK'u'⟩ :=
    Q₁.reverse.property.exists_isFromToPathWithEnds (X := ({y} : Set V)) (Y := V(P.val))
      (mem_singleton y) hx
  have he : y' = y := hy'
  subst y'
  let D : TripodPath S.G u' y := ⟨K',hK'.symm⟩
  have hDQ : D.verts ⊆ Q.verts := hK'Q₁.vertexSet_mono.trans hQ₁
  have hDuF : u' ∉ F := by
    intro hF
    exact (hPF _ hu' hF).elim
      (fun e => hQr _ (hDQ D.left_mem) (e.symm ▸ mem_range_self t))
      (fun e => hQr _ (hDQ D.left_mem) (e.symm ▸ mem_range_self d))
  have hDF (w) (hw : w ∈ D.verts) (hF : w ∈ F) : w = y :=
    (hQa w (hDQ hw) hF).trans (hQ₁₂meet a (hQa w (hDQ hw) hF ▸ hK'Q₁.vertexSet_mono hw) Q₂.right_mem)
  have hDP (w) (hw : w ∈ D.verts) (hp' : w ∈ P.verts) : w = u' :=
    show w ∈ ({u'} : Set V) from hK'u' ▸ ⟨hw,hp'⟩
  have hDyC (w) (hw : w ∈ D.verts) (hne : w ≠ y) : w ∉ cut := by
    rintro (rfl | rfl | rfl)
    · exact hQr _ (hDQ hw) (mem_range_self p)
    · exact hQr _ (hDQ hw) (mem_range_self q)
    · exact hne rfl
  obtain ⟨P₁',P₂',hP₁₂',hP₁₂meet'⟩ := P.split hu'
  have hDL (w) (hw : w ∈ D.verts) (hwL : w ∈ V(L.val)) : w = y := by
    by_contra hn
    obtain ⟨J,J',hJJ',hJJ'meet⟩ := D.split hw
    have hJD : J.verts ⊆ D.verts := hJJ' ▸ subset_union_left
    have hyJ : y ∉ J.verts := fun h => hn (hJJ'meet _ h J'.right_mem).symm
    obtain ⟨U,hU⟩ := J.exists_walk
    exact hP₁ P₁' (hP₁₂' ▸ subset_union_left)
      (fun h => hDuF ((hP₁₂meet' _ h P₂'.right_mem) ▸ hrF (mem_range_self d)))
      U (Or.inr ⟨hwL,hn⟩) (fun w h => hDyC w (hJD (hU w h)) (fun e => hyJ (e ▸ hU w h)))
      (fun w h => hQr w (hDQ (hJD (hU w h))))
  obtain ⟨U,hUa,hUc⟩ := hint t ht.1 ht.2
  have haU : p ≤ U.a := le_of_not_gt (fun h => hp ⟨U,h,ht.1.trans hUc⟩)
  have hcU : U.c ≤ q := le_of_not_gt (fun h => hq ⟨U,hUa.trans ht.2,h⟩)
  have hDB (w) (hw : w ∈ D.verts) (hwB : w ∈ U.body) : w = y := by
    by_contra hn
    have hwX : w ∈ X := Or.inr ⟨fun h => hn (hDF w hw h),fun h => hn (hDL w hw h),U,haU,hcU,hwB⟩
    obtain ⟨J,J',hJJ',hJJ'meet⟩ := D.split hw
    have hJD : J.verts ⊆ D.verts := hJJ' ▸ subset_union_left
    have hyJ : y ∉ J.verts := fun h => hn (hJJ'meet _ h J'.right_mem).symm
    obtain ⟨W,hW⟩ := J.reverse.exists_walk
    exact hP₂ P₂' (hP₁₂' ▸ subset_union_right)
      (fun h => hDuF ((hP₁₂meet' _ P₁'.left_mem h) ▸ hrF (mem_range_self t)))
      W hwX (fun w hw => hDyC w (hJD (hW w hw)) (fun e => hyJ (e ▸ hW w hw)))
      (fun w hw => hQr w (hDQ (hJD (hW w hw))))
  have hPB (w) (hw : w ∈ V(P.val)) (h : w ∈ U.body) : w = r t :=
    (hBody U haU hcU h).elim (hPX w hw) (fun hg => (disjoint_left.mp hPC hw hg).elim)
  have hPF' (w) (hw : w ∈ V(P.reverse.val)) (h : w ∈ F) : w = r d ∨ w = r t :=
    (hPF w hw h).symm
  by_cases hdp : d < p
  · obtain ⟨U',hU'a,hU'c⟩ := U.enlarged_of_new_chord_before hr hrF P.reverse D
      (hdp.trans_le haU) hUa hu' hDuF hPB hPL hPF' hDP hDB hDL hDF
    exact hp ⟨U',hU'a.symm ▸ hdp,hU'c.symm ▸ ht.1⟩
  · have hqd : q < d := lt_of_not_ge (fun h => hd ⟨le_of_not_gt hdp,h⟩)
    obtain ⟨U',hU'c,hU'a⟩ := U.enlarged_of_new_chord_after hr hrF P.reverse D
      (hcU.trans_lt hqd) hUc hu' hDuF hPB hPL hPF' hDP hDB hDL hDF
    exact hq ⟨U',hU'a.symm ▸ ht.2,hU'c.symm ▸ hqd⟩

/-- Over a stable, chordless frame rail, a tripod has a minimum-leg
replacement with an escape to a second frame vertex outside the rail.
Four-connectivity rules out the three vertices separating the
sheltered part from the rest of the frame. -/
theorem exists_escape {S : Society V E} {F : Set V} {n : ℕ} {r : Fin n → V}
    {y z : V} {L : TripodPath S.G y z} (T : FrameTripod S.G F r y z L)
    (hconn : S.IsKConnected 4) (hr : Function.Injective r) (hrF : range r ⊆ F)
    (hFG : F ⊆ V(S.G)) (hbar : S.Ω.bar ⊆ F)
    (hbarRail : ∀ i, r i ∈ S.Ω.bar → i.val = 0 ∨ i.val + 1 = n)
    (hchord : ∀ i j, S.G.Adj (r i) (r j) → i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
    (hstable : ∀ x ∈ V(S.G), x ∉ F →
      ∃ a ∈ F \ range r, ∃ W : GraphWalk S.G x a, ∀ w ∈ W.support, w ∈ F → w = a)
    (hyF : y ∈ F → y = z) (hzRail : z ∉ range r) :
    ∃ (v : V) (K : TripodPath S.G v z) (U : FrameTripod S.G F r v z K), (v ∈ F → v = z) ∧
      Nonempty U.Escape := by
  classical
  let candidate (m : ℕ) := ∃ (v : V) (K : TripodPath S.G v z),
    V(K.val).ncard = m ∧ (v ∈ F → v = z) ∧ Nonempty (FrameTripod S.G F r v z K)
  have hEx : ∃ m, candidate m := ⟨V(L.val).ncard,y,L,rfl,hyF,⟨T⟩⟩
  obtain ⟨v,K,hKm,hKv,⟨U⟩⟩ := Nat.find_spec hEx
  have hmin (w) (D : TripodPath S.G w z) (hD : V(D.val) ⊂ V(K.val)) (hyD : w ∈ F → w = z) :
      IsEmpty (FrameTripod S.G F r w z D) := by
    refine ⟨fun W => ?_⟩
    have hge := Nat.find_min' hEx (show candidate V(D.val).ncard from ⟨w,D,rfl,hyD,⟨W⟩⟩)
    have hlt := ncard_lt_ncard hD K.property.vertexSet_finite
    omega
  by_contra! hn
  exact U.no_escape_of_minimum hconn hr hrF hFG hbar hbarRail hchord hstable hKv hzRail hmin
    (fun Q => hn v K Q hKv)


private theorem route_to_origin_of_wing (T : FrameTripod G F r y z L) {p : Fin n}
    (W : TripodPath G (r p) T.x) {u : V} (hu : u ∈ W.verts) (huF : u ∉ F)
    (hWF : ∀ w ∈ W.verts, w ∈ F → w = r p)
    (hWJ : ∀ w ∈ W.verts, w ∈ T.J.verts → w = T.x)
    (hWB : W.verts ⊆ T.body) :
    ∃ U : TripodPath G u y, U.verts ⊆ T.body ∧ ∀ w ∈ U.verts, w ∈ F → w = y := by
  obtain ⟨A,B,hAB,hABmeet⟩ := W.split hu
  have hBW : B.verts ⊆ W.verts := hAB ▸ subset_union_right
  have hBJ (w) (hw : w ∈ B.verts) (hJ : w ∈ T.J.verts) : w = T.x := hWJ w (hBW hw) hJ
  refine ⟨B.append T.J hBJ, union_subset (hBW.trans hWB) (fun _ => T.mem_body_of_join),?_⟩
  intro w hw hwF
  rcases (show w ∈ B.verts ∪ T.J.verts from hw) with h | h
  · have e := hWF w (hBW h) hwF
    exact (huF ((hABmeet w (e ▸ A.left_mem) h) ▸ hwF)).elim
  · exact T.cleanJ w h hwF

private theorem route_to_origin (T : FrameTripod G F r y z L) {u : V} (hu : u ∈ T.body) (huF : u ∉ F) :
    ∃ U : TripodPath G u y, U.verts ⊆ T.body ∧ ∀ w ∈ U.verts, w ∈ F → w = y := by
  rcases T.body_mem_iff.mp hu with h | h | h | h
  · exact T.route_to_origin_of_wing T.A h huF T.cleanA T.meetAJ (fun _ => T.mem_body_of_left)
  · exact T.route_to_origin_of_wing T.C h huF T.cleanC T.meetCJ (fun _ => T.mem_body_of_right)
  · obtain ⟨A,B,hAB,hABmeet⟩ := T.B.split h
    have hBW : B.verts ⊆ T.B.verts := hAB ▸ subset_union_right
    refine ⟨B,hBW.trans (fun _ => T.mem_body_of_stem),?_⟩
    intro w hw hwF
    exact (T.cleanB w (hBW hw) hwF).resolve_left (fun e =>
      huF ((hABmeet w (e ▸ A.left_mem) hw) ▸ hwF))
  · obtain ⟨A,B,hAB,_⟩ := T.J.split h
    have hBW : B.verts ⊆ T.J.verts := hAB ▸ subset_union_right
    exact ⟨B,hBW.trans (fun _ => T.mem_body_of_join),fun w hw hwF => T.cleanJ w (hBW hw) hwF⟩

/-- An escape that starts off the rail joins the old and new exterior
vertices by a path clean with respect to the entire frame. -/
theorem Escape.path_between_exits {T : FrameTripod G F r y z L} (X : T.Escape)
    (hyF : y ∈ F → y = z) (hx : X.u ∈ T.body) (hxF : X.u ∉ F) :
    ∃ Q : TripodPath G z X.v, ∀ w ∈ V(Q.val), w ∈ F → w = z ∨ w = X.v := by
  obtain ⟨U,hUB,hUF⟩ := T.route_to_origin hx hxF
  have hUL (w) (hw : w ∈ U.verts) (hwL : w ∈ L.verts) : w = y :=
    T.body_inter_leg (hUB hw) hwL
  let B := U.append L hUL
  have hBX (w) (hw : w ∈ B.reverse.verts) (hwX : w ∈ V(X.path.val)) : w = X.u :=
    (show w ∈ U.verts ∪ L.verts from hw).elim (fun h => X.bodyMeet w hwX (hUB h))
      (fun h => (disjoint_left.mp X.legDisjoint hwX h).elim)
  refine ⟨B.reverse.append X.path hBX,?_⟩
  intro w hw hwF
  rcases (show w ∈ (U.verts ∪ L.verts) ∪ V(X.path.val) from hw) with (hU | hL) | hX
  · have e := hUF w hU hwF
    exact Or.inl (e.trans (hyF (e ▸ hwF)))
  · exact Or.inl ((T.cleanL w hL hwF).elim (fun e => e.trans (hyF (e ▸ hwF))) id)
  · exact Or.inr ((X.clean w hX hwF).resolve_left (fun e => hxF (e ▸ hwF)))

/-- A sheltered source of an escape gives a clean trunk and side paths. -/
theorem Escape.tunnel {T : FrameTripod G F r y z L} (X : T.Escape)
    (hr : Function.Injective r) (hrF : range r ⊆ F) (hyF : y ∈ F → y = z)
    {t : Fin n} (hat : T.a < t) (htc : t < T.c) (ht : X.u = r t) :
    Nonempty (Tunnel G F r z X.v) := by
  let P : TripodPath G (r t) X.v := X.path.renameLeft ht
  exact T.tunnel_of_sheltered_attachment hr hrF hyF P hat htc (fun w hw hb => (X.bodyMeet w hw hb).trans ht)
    X.legDisjoint (fun w hw hf => (X.clean w hw hf).imp_left (fun e => e.trans ht))

/-- Two frame-clean paths from ordered contacts on the rail to two
specified exterior vertices. -/
structure ExitPair (G : Graph V E) (F : Set V) {n : ℕ} (r : Fin n → V) (z v : V) where
  p : Fin n
  q : Fin n
  pq : p < q
  first : TripodPath G (r p) z
  second : TripodPath G (r q) v
  cleanFirst : ∀ w ∈ V(first.val), w ∈ F → w = r p ∨ w = z
  cleanSecond : ∀ w ∈ V(second.val), w ∈ F → w = r q ∨ w = v
  disjoint : Disjoint V(first.val) V(second.val)

private theorem exitPair_of_routes {T : FrameTripod G F r y z L}
    (X : T.Escape) (hyF : y ∈ F → y = z) {p q : Fin n}
    (hpq : p < q) (A : TripodPath G (r p) y) (B : TripodPath G (r q) X.v)
    (hABody : A.verts ⊆ T.body)
    (hAL : ∀ w ∈ A.verts, w ∈ F → w = r p ∨ w = y)
    (hBL : ∀ w ∈ B.verts, w ∈ F → w = r q ∨ w = X.v)
    (hd : Disjoint A.verts B.verts) (hBd : Disjoint L.verts B.verts) :
    Nonempty (ExitPair G F r z X.v) := by
  have hAB (w) (hw : w ∈ A.verts) (hL : w ∈ L.verts) : w = y := T.body_inter_leg (hABody hw) hL
  refine ⟨⟨p,q,hpq,A.append L hAB,B,?_,hBL,hd.union_left hBd⟩⟩
  intro w hw hwF
  rcases (show w ∈ A.verts ∪ L.verts from hw) with hA | hL
  · exact (hAL w hA hwF).imp_right (fun e => e.trans (hyF (e ▸ hwF)))
  · exact Or.inr ((T.cleanL w hL hwF).elim (fun e => e.trans (hyF (e ▸ hwF))) id)

private theorem exitPair_of_feeders {T : FrameTripod G F r y z L}
    (X : T.Escape) (hyF : y ∈ F → y = z) {p q : Fin n}
    (hpq : p < q) (A : TripodPath G (r p) y) (B : TripodPath G (r q) X.u)
    (hABody : A.verts ⊆ T.body) (hBBody : B.verts ⊆ T.body)
    (hAL : ∀ w ∈ A.verts, w ∈ F → w = r p ∨ w = y)
    (hBL : ∀ w ∈ B.verts, w ∈ F → w = r q)
    (hxF : X.u ∉ F) (hyB : y ∉ B.verts)
    (hd : Disjoint A.verts B.verts) :
    Nonempty (ExitPair G F r z X.v) := by
  have hBX (w) (hw : w ∈ B.verts) (hX : w ∈ V(X.path.val)) : w = X.u :=
    X.bodyMeet w hX (hBBody hw)
  refine exitPair_of_routes X hyF hpq A (B.append X.path hBX) hABody hAL ?_ ?_ ?_
  · intro w hw hwF
    exact (show w ∈ B.verts ∪ V(X.path.val) from hw).elim
      (fun h => Or.inl (hBL w h hwF))
      (fun h => Or.inr ((X.clean w h hwF).resolve_left (fun e => hxF (e ▸ hwF))))
  · rw [disjoint_left]
    intro w hw h
    exact (show w ∈ B.verts ∪ V(X.path.val) from h).elim (disjoint_left.mp hd hw)
      (fun h => disjoint_left.mp hd hw ((X.bodyMeet w h (hABody hw)).symm ▸ B.right_mem))
  · rw [disjoint_left]
    intro w hw h
    exact (show w ∈ B.verts ∪ V(X.path.val) from h).elim
      (fun e => hyB ((T.body_inter_leg (hBBody e) hw) ▸ e))
      (fun e => disjoint_left.mp X.legDisjoint e hw)


private theorem Escape.exitPair {T : FrameTripod G F r y z L}
    (X : T.Escape) (hr : Function.Injective r) (hrF : range r ⊆ F) (hyF : y ∈ F → y = z) :
    Nonempty (ExitPair G F r z X.v) := by
  let A := T.A.append T.J T.meetAJ
  have hAB (w) (hw : w ∈ A.verts) : w ∈ T.body :=
    (show w ∈ T.A.verts ∪ T.J.verts from hw).elim T.mem_body_of_left T.mem_body_of_join
  have hAF (w) (hw : w ∈ A.verts) (hF : w ∈ F) : w = r T.a ∨ w = y :=
    (show w ∈ T.A.verts ∪ T.J.verts from hw).elim
      (fun h => Or.inl (T.cleanA w h hF)) (fun h => Or.inr (T.cleanJ w h hF))
  have hBBody : T.B.verts ⊆ T.body := fun _ => T.mem_body_of_stem
  have huy : X.u ≠ y := fun e => disjoint_left.mp X.legDisjoint X.path.property.left_mem (e.symm ▸ L.left_mem)
  rcases X.source with ⟨hx,hxF⟩ | ⟨t,hat,htc,ht⟩
  · rcases T.body_mem_iff.mp hx with hA | hC | hB | hJ
    · obtain ⟨A₁,A₂,hA₁₂,hA₁₂meet⟩ := T.A.split hA
      have hA₂ : A₂.verts ⊆ T.A.verts := hA₁₂ ▸ subset_union_right
      have hCA (w) (hw : w ∈ T.C.verts) (h : w ∈ A₂.reverse.verts) : w = T.x :=
        T.meetAC w (hA₂ h) hw
      let B := T.C.append A₂.reverse hCA
      refine exitPair_of_feeders X hyF T.bc T.B B hBBody ?_ T.cleanB ?_ hxF ?_ ?_
      · intro w hw
        exact (show w ∈ T.C.verts ∪ A₂.verts from hw).elim
          T.mem_body_of_right (fun h => T.mem_body_of_left (hA₂ h))
      · intro w hw hF
        rcases (show w ∈ T.C.verts ∪ A₂.verts from hw) with hC | h
        · exact T.cleanC w hC hF
        · have e := T.cleanA w (hA₂ h) hF
          exact (hxF ((hA₁₂meet w (e ▸ A₁.left_mem) h) ▸ hF)).elim
      · intro hy
        exact (show y ∈ T.C.verts ∪ A₂.verts from hy).elim
          (fun h => disjoint_left.mp T.meetCL h L.left_mem)
          (fun h => disjoint_left.mp T.meetAL (hA₂ h) L.left_mem)
      · exact T.meetCB.symm.union_right (T.meetAB.symm.mono_right hA₂)
    · obtain ⟨C,D,hCD,_⟩ := T.C.split hC
      have hCC : C.verts ⊆ T.C.verts := hCD ▸ subset_union_left
      exact exitPair_of_feeders X hyF T.bc T.B C hBBody
        (hCC.trans (fun _ => T.mem_body_of_right)) T.cleanB (fun w hw hf => T.cleanC w (hCC hw) hf)
        hxF (fun h => disjoint_left.mp T.meetCL (hCC h) L.left_mem) (T.meetCB.symm.mono_right hCC)
    · obtain ⟨B,D,hBD,hBDmeet⟩ := T.B.split hB
      have hBB : B.verts ⊆ T.B.verts := hBD ▸ subset_union_left
      have hyB : y ∉ B.verts := fun h => huy (hBDmeet y h D.right_mem).symm
      refine exitPair_of_feeders X hyF T.ab A B hAB (hBB.trans hBBody) hAF ?_ hxF hyB ?_
      · exact fun w hw hf => (T.cleanB w (hBB hw) hf).resolve_right (fun e => hyB (e ▸ hw))
      · rw [disjoint_left]
        intro w hw h
        exact (show w ∈ T.A.verts ∪ T.J.verts from hw).elim
          (fun hA => disjoint_left.mp T.meetAB hA (hBB h)) (fun hJ => hyB ((T.meetBJ w (hBB h) hJ) ▸ h))
    · obtain ⟨J,D,hJD,hJDmeet⟩ := T.J.split hJ
      have hJJ : J.verts ⊆ T.J.verts := hJD ▸ subset_union_left
      have hyJ : y ∉ J.verts := fun h => huy (hJDmeet y h D.right_mem).symm
      have hCJ (w) (hw : w ∈ T.C.verts) (h : w ∈ J.verts) : w = T.x := T.meetCJ w hw (hJJ h)
      let B := T.C.append J hCJ
      refine exitPair_of_feeders X hyF T.bc T.B B hBBody ?_ T.cleanB ?_ hxF ?_ ?_
      · intro w hw
        exact (show w ∈ T.C.verts ∪ J.verts from hw).elim
          T.mem_body_of_right (fun h => T.mem_body_of_join (hJJ h))
      · intro w hw hF
        exact (show w ∈ T.C.verts ∪ J.verts from hw).elim (fun h => T.cleanC w h hF)
          (fun h => (hyJ ((T.cleanJ w (hJJ h) hF) ▸ h)).elim)
      · intro hy
        exact (show y ∈ T.C.verts ∪ J.verts from hy).elim
          (fun h => disjoint_left.mp T.meetCL h L.left_mem) hyJ
      · rw [disjoint_left]
        intro w hw hb
        exact (show w ∈ T.C.verts ∪ J.verts from hb).elim
          (fun h => disjoint_left.mp T.meetCB h hw) (fun h => hyJ ((T.meetBJ w hw (hJJ h)) ▸ h))
  · let P : TripodPath G (r t) X.v := X.path.renameLeft ht
    refine exitPair_of_routes X hyF hat A P hAB hAF
      (fun w hw hf => (X.clean w hw hf).imp_left (fun e => e.trans ht)) ?_ X.legDisjoint.symm
    rw [disjoint_left]
    intro w hw h
    have e := (X.bodyMeet w h (hAB w hw)).trans ht
    rcases hAF w hw (e.symm ▸ hrF (mem_range_self t)) with hA | hy
    · exact hat.ne (hr (hA.symm.trans e))
    · exact disjoint_left.mp X.legDisjoint h (hy.symm ▸ L.left_mem)

/-- The two exterior endpoints of an escape can be connected to the
rail in either order by disjoint frame-clean paths. Choosing the order
along a common rim block produces a two-contact cross. -/
theorem Escape.exitPairs {T : FrameTripod G F r y z L} (X : T.Escape)
    (hr : Function.Injective r) (hrF : range r ⊆ F) (hyF : y ∈ F → y = z) :
    Nonempty (ExitPair G F r z X.v) ∧ Nonempty (ExitPair G F r X.v z) := by
  refine ⟨X.exitPair hr hrF hyF,?_⟩
  have hrr : Function.Injective (fun i : Fin n => r i.rev) := fun _ _ h => Fin.rev_injective (hr h)
  have hrF' : range (fun i : Fin n => r i.rev) ⊆ F := by
    rintro _ ⟨i,rfl⟩
    exact hrF (mem_range_self i.rev)
  let X' : T.reverse.Escape :=
    { u := X.u, v := X.v, path := X.path
      source := by
        rcases X.source with ⟨h,hF⟩ | ⟨t,hat,htc,ht⟩
        · exact Or.inl ⟨T.body_reverse.symm ▸ h,hF⟩
        · exact Or.inr ⟨t.rev,Fin.rev_lt_rev.mpr htc,Fin.rev_lt_rev.mpr hat,by simpa using ht⟩
      target := by
        refine ⟨X.target.1,?_⟩
        rintro ⟨i,hi⟩
        exact X.target.2 ⟨i.rev,hi⟩
      bodyMeet := fun w hw hB => X.bodyMeet w hw (T.body_reverse ▸ hB)
      legDisjoint := X.legDisjoint
      clean := X.clean }
  obtain ⟨Q⟩ := X'.exitPair hrr hrF' hyF
  exact ⟨⟨Q.q.rev,Q.p.rev,Fin.rev_lt_rev.mpr Q.pq,Q.second,Q.first,
    Q.cleanSecond,Q.cleanFirst,Q.disjoint.symm⟩⟩

end FrameTripod
end Paper2.ExtKNTW18Leaps
