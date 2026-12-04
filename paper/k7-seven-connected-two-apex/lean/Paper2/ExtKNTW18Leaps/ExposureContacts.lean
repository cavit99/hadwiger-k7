module

public import Paper2.ExtKNTW18Leaps.Exposure
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section3c
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e
import GraphMinor.GM14.AnnulusRural

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem iterate_forward_cancel (Ω : CyclicPerm V) (n : ℕ)
    {a : V} (ha : a ∈ Ω.bar) :
    (Ω.reverse.toFun^[n]) ((Ω.toFun^[n]) a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (f := Ω.reverse.toFun),
      Function.iterate_succ_apply' (f := Ω.toFun)]
    change (Ω.reverse.toFun^[n]) (Ω.invFunBar (Ω.toFun ((Ω.toFun^[n]) a))) = a
    rw [Ω.invFunBar_toFun (Ω.iterate_mem n ha)]
    exact ih

private theorem firstHit_reverse (Ω : CyclicPerm V) {X : Set V} {a b : V}
    (ha : a ∈ Ω.bar) (haX : a ∈ X) (h : Ω.FirstHitIn X a b) :
    Ω.reverse.FirstHitIn X b a := by
  obtain ⟨n, hn, hab, _, hmin⟩ := h
  refine ⟨n, hn, hab ▸ iterate_forward_cancel Ω n ha, haX, ?_⟩
  intro j hj hjn
  have heq : (Ω.toFun^[j]) ((Ω.toFun^[n - j]) a) = b := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hjn.le, hab]
  rw [← heq, iterate_forward_cancel Ω j (Ω.iterate_mem (n - j) ha)]
  exact hmin (n - j) (by omega) (by omega)

theorem clockwise_reverse (Ω : CyclicPerm V) {L : List V}
    (h : Ω.IsClockwiseSeq L) : Ω.reverse.IsClockwiseSeq L.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, fun _ hv => h.2.1 _ (List.mem_reverse.mp hv), ?_⟩
  intro i hi
  have hi' : i < L.length := by simpa only [List.length_reverse] using hi
  let j := L.length - 1 - i
  let p := L.length - 1 - ((i + 1) % L.length)
  have hj : j < L.length := by dsimp [j]; omega
  have hp : p < L.length := by dsimp [p]; omega
  have hsucc : (p + 1) % L.length = j := by
    by_cases hi₁ : i + 1 < L.length
    · rw [show p + 1 = j by dsimp [p, j]; rw [Nat.mod_eq_of_lt hi₁]; omega]
      exact Nat.mod_eq_of_lt hj
    · have he : i + 1 = L.length := by omega
      have hp₁ : p + 1 = L.length := by dsimp [p]; rw [he, Nat.mod_self]; omega
      rw [hp₁, Nat.mod_self]
      dsimp [j]
      omega
  have hrev := firstHit_reverse Ω (h.2.1 _ (List.getElem_mem hp))
    (List.getElem_mem hp) (h.2.2 p hp)
  have hset : {v | v ∈ L.reverse} = {v | v ∈ L} := by ext v; simp
  simp only [hset, List.getElem_reverse, List.length_reverse]
  change Ω.reverse.FirstHitIn {v | v ∈ L} L[j] L[p]
  simpa only [hsucc] using hrev

/-- Split a path at two distinct vertices. The two terminal subpaths
are disjoint, and the middle subpath meets them only at the cuts. -/
theorem path_sections_at_distinct_vertices {G P : Graph V E} {a b x y : V}
    (hP : IsGraphPathWithEnds G P a b) (hx : x ∈ V(P)) (hy : y ∈ V(P)) (hxy : x ≠ y) :
    ∃ (X Y M : Graph V E) (u v : V), ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
      IsGraphPathWithEnds P X x u ∧ IsGraphPathWithEnds P Y y v ∧
      IsGraphPathWithEnds P M x y ∧ Disjoint V(X) V(Y) ∧
      V(M) ∩ V(X) ⊆ {x} ∧ V(M) ∩ V(Y) ⊆ {y} := by
  obtain ⟨P₁, P₂, h₁, h₂, hp₁, hp₂, hp, hi, _⟩ := hP.exists_split_at hx
  have hy' : y ∈ V(P₁) ∪ V(P₂) := by rwa [← vertexSet_subgraphUnion P P₁ P₂, hp]
  rcases hy' with hy₁ | hy₂
  · obtain ⟨Y, M, hyP, hmP, hY, hM, _, hMY, _⟩ := hp₁.exists_split_at hy₁
    have hxm : x ∈ V(M) := hM.right_mem
    refine ⟨P₂, Y, M, b, a, Or.inr ⟨rfl, rfl⟩, hp₂, hY.symm.mono h₁,
      hM.symm.mono h₁, ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      have hzx : z = x := show z ∈ ({x} : Set V) from hi ▸ ⟨hyP.vertexSet_mono hz', hz⟩
      have hzy : z = y := show z ∈ ({y} : Set V) from hMY ▸ ⟨hz', hzx.symm ▸ hxm⟩
      exact hxy (hzx.symm.trans hzy)
    · intro z hz
      exact hi ▸ ⟨hmP.vertexSet_mono hz.1, hz.2⟩
    · intro z hz
      exact hMY ▸ ⟨hz.2, hz.1⟩
  · obtain ⟨M, Y, hmP, hyP, hM, hY, _, hMY, _⟩ := hp₂.exists_split_at hy₂
    have hxm : x ∈ V(M) := hM.left_mem
    refine ⟨P₁, Y, M, a, b, Or.inl ⟨rfl, rfl⟩, hp₁.symm, hY.mono h₂, hM.mono h₂,
      ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      have hzx : z = x := show z ∈ ({x} : Set V) from hi ▸ ⟨hz, hyP.vertexSet_mono hz'⟩
      have hzy : z = y := show z ∈ ({y} : Set V) from hMY ▸ ⟨hzx.symm ▸ hxm, hz'⟩
      exact hxy (hzx.symm.trans hzy)
    · intro z hz
      exact hi ▸ ⟨hz.2, hmP.vertexSet_mono hz.1⟩
    · exact hMY.subset

private theorem swap_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩

private theorem terminal_section_boundary {P X Y : Graph V E} {a b : V}
    (hP : IsBump S P a b) (hX : X ≤ P) (hb : b ∈ V(Y))
    (hXY : Disjoint V(X) V(Y)) : V(X) ∩ S.Ω.bar ⊆ {a} := by
  intro z hz
  rcases hP.2 ⟨hX.vertexSet_mono hz.1, hz.2⟩ with e | e
  · exact e
  · exact (Set.disjoint_left.mp hXY hz.1 (e.symm ▸ hb)).elim

private theorem bump_of_joined_sections {X Y R : Graph V E} {a x y b : V}
    (hX : IsGraphPathWithEnds S.G X a x) (hR : IsGraphPathWithEnds S.G R x y)
    (hY : IsGraphPathWithEnds S.G Y y b)
    (hXR : V(X) ∩ V(R) ⊆ {x}) (hRY : V(R) ∩ V(Y) ⊆ {y})
    (hXY : Disjoint V(X) V(Y))
    (hXbar : V(X) ∩ S.Ω.bar ⊆ {a}) (hYbar : V(Y) ∩ S.Ω.bar ⊆ {b})
    (hRbar : V(R) ∩ S.Ω.bar ⊆ {x, y})
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) :
    IsBump S (subgraphUnion S.G (subgraphUnion S.G X R) Y) a b := by
  have hXR' := subset_antisymm hXR (singleton_subset_iff.mpr ⟨hX.right_mem, hR.left_mem⟩)
  have hRY' := subset_antisymm hRY (singleton_subset_iff.mpr ⟨hR.right_mem, hY.left_mem⟩)
  have hpath := (hX.subgraphUnion hR hXR').subgraphUnion hY (by
    rw [vertexSet_subgraphUnion, union_inter_distrib_right, hXY.inter_eq, empty_union, hRY'])
  refine ⟨⟨hpath, fun e => Set.disjoint_left.mp hXY hX.left_mem (e.symm ▸ hY.right_mem), ha, hb⟩, ?_⟩
  rintro z ⟨(hzX | hzR) | hzY, hzbar⟩
  · exact Or.inl (hXbar ⟨hzX, hzbar⟩)
  · rcases hRbar ⟨hzR, hzbar⟩ with rfl | rfl
    · exact Or.inl (hXbar ⟨hX.right_mem, hzbar⟩)
    · exact Or.inr (hYbar ⟨hY.left_mem, hzbar⟩)
  · exact Or.inr (hYbar ⟨hzY, hzbar⟩)

private theorem pairwise_four_paths {A B C D : Graph V E}
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D)) :
    Pairwise (fun (i j : Fin 4) =>
      Disjoint V((![A, B, C, D] : Fin 4 → Graph V E) i) V((![A, B, C, D] : Fin 4 → Graph V E) j)) := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (h rfl).elim
    | assumption
    | exact hAB.symm
    | exact hAC.symm
    | exact hAD.symm
    | exact hBC.symm
    | exact hBD.symm
    | exact hCD.symm

private theorem separated_doublecross_of_connector
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {A B C D K : Graph V E} {a b c d e f g h x y : V}
    (horder : Ω.IsClockwiseSeq [a, b, c, d, e, f, g, h])
    (hA : IsBump S A a c) (hB : IsBump S B b d) (hC : IsBump S C e g) (hD : IsBump S D f h)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D))
    (hK : IsGraphPathWithEnds S.G K x y) (hxA : x ∈ V(A)) (hyC : y ∈ V(C))
    (hx : x ≠ c) (hy : y ≠ g)
    (hKA : Disjoint (V(K) \ {x, y}) V(A)) (hKB : Disjoint (V(K) \ {x, y}) V(B))
    (hKC : Disjoint (V(K) \ {x, y}) V(C)) (hKD : Disjoint (V(K) \ {x, y}) V(D)) :
    HasSeparatedDoublecross S := by
  refine ⟨Ω, ![a, b, e, f], ![c, d, g, h], ![A, B, C, D], K, x, y, hΩ, horder,
    ?_, pairwise_four_paths hAB hAC hAD hBC hBD hCD, hK, ⟨Or.inl hxA, ?_⟩, ⟨Or.inl hyC, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  · change x ∉ ({b, c, h} : Set V)
    rintro (rfl | e | rfl)
    · exact Set.disjoint_left.mp hAB hxA hB.1.1.left_mem
    · exact hx e
    · exact Set.disjoint_left.mp hAD hxA hD.1.1.right_mem
  · change y ∉ ({d, g, f} : Set V)
    rintro (rfl | e | rfl)
    · exact Set.disjoint_left.mp hBC hB.1.1.right_mem hyC
    · exact hy e
    · exact Set.disjoint_left.mp hCD hyC hD.1.1.left_mem
  · apply disjoint_iUnion_right.mpr
    intro i
    fin_cases i
    · exact hKA
    · exact hKB
    · exact hKC
    · exact hKD

/-- Two disjoint exposures into a single middle bump produce a separated
doublecross. The portion of that bump between the contacts is the
connector. Either contact may be a boundary foot. -/
theorem Leap.separated_doublecross_of_same_middle_contacts {k : ℕ} (L : Leap S k)
    {i j l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjl : j < l)
    {X Y R Q : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) x')
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRQ : Disjoint V(R) V(Q)) (hy : y ∈ V(L.path j)) (hy' : y' ∈ V(L.path j))
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r))) :
    HasSeparatedDoublecross S := by
  have hj := hi.trans hij
  have hl := hj.trans hjl
  have h0j := L.disjoint hj.ne
  have hxi : x ∈ V(L.path 0) := hX.le.vertexSet_mono hX.right_mem
  have hxi' : x' ∈ V(L.path 0) := hY.le.vertexSet_mono hY.right_mem
  have hyy : y ≠ y' := fun e => Set.disjoint_left.mp hRQ hR.right_mem (e.symm ▸ hQ.right_mem)
  have hcc : S.Ω.IsClockwiseSeq
      [L.left 0, L.left i, L.left j, L.left l, L.right 0, L.right l, L.right j, L.right i] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft i, leapLeft j, leapLeft l,
        leapRight 0, leapRight l, leapRight j, leapRight i])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        have hbound := l.isLt
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi.ne',
          Leap.right_val hj.ne', Leap.right_val hl.ne', Fin.val_zero] at *
        omega))
  obtain ⟨I, J, K, u, v, huv, hI, hJ, hK, hIJ, hKI, hKJ⟩ :=
    path_sections_at_distinct_vertices (L.bump j).1.1 hy hy' hyy
  have hm : IsBump S (L.path j) u v := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact L.bump j
    · exact swap_bump (L.bump j)
  have hXbar := terminal_section_boundary (L.bump 0) hX.le hY.left_mem hXY
  have hYbar := terminal_section_boundary (swap_bump (L.bump 0)) hY.le hX.left_mem hXY.symm
  have hIbar := terminal_section_boundary hm hI.le hJ.right_mem hIJ
  have hJbar := terminal_section_boundary (swap_bump hm) hJ.le hI.right_mem hIJ.symm
  have contact {B : Graph V E} {a b z : V}
      (h : Disjoint (V(B) \ {a, b}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
      (hz : z ∈ V(B)) (hz' : z ∈ S.Ω.bar ∪ ⋃ r, V(L.path r)) : z = a ∨ z = b := by
    by_contra! hn
    exact Set.disjoint_left.mp h ⟨hz, fun e => e.elim hn.1 hn.2⟩ hz'
  have in_frame {r : Fin (k + 1)} {z : V} (hz : z ∈ V(L.path r)) :
      z ∈ S.Ω.bar ∪ ⋃ r, V(L.path r) :=
    Or.inr (mem_iUnion.mpr ⟨r, hz⟩)
  have disjoint_section {B W : Graph V E} {a b : V} {r : Fin (k + 1)}
      (h : Disjoint (V(B) \ {a, b}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
      (hw : W ≤ L.path r) (ha : a ∉ V(W)) (hb : b ∉ V(W)) : Disjoint V(B) V(W) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases contact h hz (in_frame (hw.vertexSet_mono hz')) with rfl | rfl
    · exact ha hz'
    · exact hb hz'
  have hXR : V(X) ∩ V(R) ⊆ {x} := by
    intro z hz
    exact (contact hRint hz.2 (in_frame (hX.le.vertexSet_mono hz.1))).resolve_right
      (fun e => Set.disjoint_left.mp h0j (hX.le.vertexSet_mono (e ▸ hz.1)) hy)
  have hYQ : V(Y) ∩ V(Q) ⊆ {x'} := by
    intro z hz
    exact (contact hQint hz.2 (in_frame (hY.le.vertexSet_mono hz.1))).resolve_right
      (fun e => Set.disjoint_left.mp h0j (hY.le.vertexSet_mono (e ▸ hz.1)) hy')
  have hRI : V(R) ∩ V(I) ⊆ {y} := by
    intro z hz
    exact (contact hRint hz.1 (in_frame (hI.le.vertexSet_mono hz.2))).resolve_left
      (fun e => Set.disjoint_left.mp h0j hxi (hI.le.vertexSet_mono (e ▸ hz.2)))
  have hQJ : V(Q) ∩ V(J) ⊆ {y'} := by
    intro z hz
    exact (contact hQint hz.1 (in_frame (hJ.le.vertexSet_mono hz.2))).resolve_left
      (fun e => Set.disjoint_left.mp h0j hxi' (hJ.le.vertexSet_mono (e ▸ hz.2)))
  let A := subgraphUnion S.G (subgraphUnion S.G X R) I
  let B := subgraphUnion S.G (subgraphUnion S.G Y Q) J
  have hA : IsBump S A (L.left 0) u :=
    bump_of_joined_sections (hX.mono (L.bump 0).1.1.le) hR (hI.mono (L.bump j).1.1.le)
      hXR hRI (h0j.mono hX.le.vertexSet_mono hI.le.vertexSet_mono) hXbar hIbar
      (fun _ hz => contact hRint hz.1 (Or.inl hz.2)) (L.bump 0).1.2.2.1 hm.1.2.2.1
  have hB : IsBump S B (L.right 0) v :=
    bump_of_joined_sections (hY.mono (L.bump 0).1.1.le) hQ (hJ.mono (L.bump j).1.1.le)
      hYQ hQJ (h0j.mono hY.le.vertexSet_mono hJ.le.vertexSet_mono) hYbar hJbar
      (fun _ hz => contact hQint hz.1 (Or.inl hz.2)) (L.bump 0).1.2.2.2 hm.1.2.2.2
  have hAB : Disjoint V(A) V(B) := by
    change Disjoint (V(X) ∪ V(R) ∪ V(I)) (V(Y) ∪ V(Q) ∪ V(J))
    simp only [disjoint_union_left, disjoint_union_right]
    refine ⟨⟨⟨⟨hXY, ?_⟩, ?_⟩, ⟨⟨?_, hRQ⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, hIJ⟩⟩
    · exact disjoint_section hRint hY.le (fun hz => Set.disjoint_left.mp hXY hX.right_mem hz)
        (fun hz => Set.disjoint_left.mp h0j (hY.le.vertexSet_mono hz) hy)
    · exact h0j.symm.mono hI.le.vertexSet_mono hY.le.vertexSet_mono
    · exact (disjoint_section hQint hX.le (fun hz => Set.disjoint_left.mp hXY hz hY.right_mem)
        (fun hz => Set.disjoint_left.mp h0j (hX.le.vertexSet_mono hz) hy')).symm
    · exact (disjoint_section hQint hI.le (fun hz => Set.disjoint_left.mp h0j hxi' (hI.le.vertexSet_mono hz))
        (fun hz => Set.disjoint_left.mp hIJ hz hJ.left_mem)).symm
    · exact h0j.mono hX.le.vertexSet_mono hJ.le.vertexSet_mono
    · exact disjoint_section hRint hJ.le (fun hz => Set.disjoint_left.mp h0j hxi (hJ.le.vertexSet_mono hz))
        (fun hz => Set.disjoint_left.mp hIJ hI.left_mem hz)
  have hAext {r : Fin (k + 1)} (hr : r ≠ 0) (hrj : r ≠ j) : Disjoint V(A) V(L.path r) := by
    change Disjoint (V(X) ∪ V(R) ∪ V(I)) (V(L.path r))
    exact (((L.disjoint hr.symm).mono_left hX.le.vertexSet_mono).union_left
      (disjoint_section hRint le_rfl (fun hz => Set.disjoint_left.mp (L.disjoint hr.symm) hxi hz)
        (fun hz => Set.disjoint_left.mp (L.disjoint hrj.symm) hy hz))).union_left
      ((L.disjoint hrj.symm).mono_left hI.le.vertexSet_mono)
  have hBext {r : Fin (k + 1)} (hr : r ≠ 0) (hrj : r ≠ j) : Disjoint V(B) V(L.path r) := by
    change Disjoint (V(Y) ∪ V(Q) ∪ V(J)) (V(L.path r))
    exact (((L.disjoint hr.symm).mono_left hY.le.vertexSet_mono).union_left
      (disjoint_section hQint le_rfl (fun hz => Set.disjoint_left.mp (L.disjoint hr.symm) hxi' hz)
        (fun hz => Set.disjoint_left.mp (L.disjoint hrj.symm) hy' hz))).union_left
      ((L.disjoint hrj.symm).mono_left hJ.le.vertexSet_mono)
  have hKext {r : Fin (k + 1)} (hrj : r ≠ j) : Disjoint (V(K) \ {y, y'}) V(L.path r) :=
    (L.disjoint hrj.symm).mono_left (sdiff_subset.trans hK.le.vertexSet_mono)
  have hKA : Disjoint (V(K) \ {y, y'}) V(A) := by
    change Disjoint (V(K) \ {y, y'}) (V(X) ∪ V(R) ∪ V(I))
    refine (((hKext hj.ne).mono_right hX.le.vertexSet_mono).union_right ?_).union_right ?_
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      rcases contact hRint hz' (in_frame (hK.le.vertexSet_mono hz.1)) with rfl | rfl
      · exact Set.disjoint_left.mp h0j hxi (hK.le.vertexSet_mono hz.1)
      · exact hz.2 (Or.inl rfl)
    · exact Set.disjoint_left.mpr fun _ hz hz' => hz.2 (Or.inl (hKI ⟨hz.1, hz'⟩))
  have hKB : Disjoint (V(K) \ {y, y'}) V(B) := by
    change Disjoint (V(K) \ {y, y'}) (V(Y) ∪ V(Q) ∪ V(J))
    refine (((hKext hj.ne).mono_right hY.le.vertexSet_mono).union_right ?_).union_right ?_
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      rcases contact hQint hz' (in_frame (hK.le.vertexSet_mono hz.1)) with rfl | rfl
      · exact Set.disjoint_left.mp h0j hxi' (hK.le.vertexSet_mono hz.1)
      · exact hz.2 (Or.inr rfl)
    · exact Set.disjoint_left.mpr fun _ hz hz' => hz.2 (Or.inr (hKJ ⟨hz.1, hz'⟩))
  have hyA : y ∈ V(A) := Or.inl (Or.inr hR.right_mem)
  have hyB : y' ∈ V(B) := Or.inl (Or.inr hQ.right_mem)
  have hl0 : y ≠ L.left 0 := fun e =>
    Set.disjoint_left.mp h0j (e.symm ▸ (L.bump 0).1.1.left_mem) hy
  have hr0 : y' ≠ L.right 0 := fun e =>
    Set.disjoint_left.mp h0j (e.symm ▸ (L.bump 0).1.1.right_mem) hy'
  have hai := hAext hi.ne' hij.ne
  have hal := hAext hl.ne' hjl.ne.symm
  have hbi := hBext hi.ne' hij.ne
  have hbl := hBext hl.ne' hjl.ne.symm
  have hil := L.disjoint (hij.trans hjl).ne
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hr := clockwise_reverse _ hcc
    change S.Ω.reverse.IsClockwiseSeq ([L.right i] ++
      [L.right j, L.right l, L.right 0, L.left l, L.left j, L.left i, L.left 0]) at hr
    exact separated_doublecross_of_connector (Or.inr rfl) hr.append_comm
      (swap_bump hB) (swap_bump (L.bump l)) (swap_bump hA) (L.bump i)
      hbl hAB.symm hbi hal.symm hil.symm hai (hK.symm.mono (L.bump j).1.1.le)
      hyB hyA hr0 hl0 (by simpa only [pair_comm y' y] using hKB)
      (by simpa only [pair_comm y' y] using hKext hjl.ne.symm)
      (by simpa only [pair_comm y' y] using hKA)
      (by simpa only [pair_comm y' y] using hKext hij.ne)
  · have hr := hcc.append_comm (L₁ := [L.left 0, L.left i, L.left j, L.left l, L.right 0, L.right l])
        (L₂ := [L.right j, L.right i])
    exact separated_doublecross_of_connector (Or.inl rfl) hr
      (swap_bump hA) (swap_bump (L.bump i)) (swap_bump hB) (L.bump l)
      hai hAB hal hbi.symm hil hbl (hK.mono (L.bump j).1.1.le)
      hyA hyB hl0 hr0 hKA (hKext hij.ne) hKB (hKext hjl.ne.symm)

private theorem exposure_meets_frame_at_ends {F : Set V} {W : Graph V E} {x y z : V}
    (h : Disjoint (V(W) \ {x, y}) F) (hz : z ∈ V(W)) (hz' : z ∈ F) : z = x ∨ z = y := by
  by_contra! hn
  exact Set.disjoint_left.mp h ⟨hz, fun e => e.elim hn.1 hn.2⟩ hz'

private theorem exposure_disjoint_of_ends {F U : Set V} {W : Graph V E} {x y : V}
    (h : Disjoint (V(W) \ {x, y}) F) (hU : U ⊆ F) (hx : x ∉ U) (hy : y ∉ U) :
    Disjoint V(W) U :=
  Set.disjoint_left.mpr fun _ hz hz' =>
    (exposure_meets_frame_at_ends h hz (hU hz')).elim (fun e => hx (e ▸ hz')) (fun e => hy (e ▸ hz'))

private theorem exposure_join_isBump {F : Set V} {X R I : Graph V E} {a x y b : V}
    (hX : IsGraphPathWithEnds S.G X a x) (hR : IsGraphPathWithEnds S.G R x y)
    (hI : IsGraphPathWithEnds S.G I y b) (hXI : Disjoint V(X) V(I))
    (hXF : V(X) ⊆ F) (hIF : V(I) ⊆ F) (hΩ : S.Ω.bar ⊆ F)
    (hRint : Disjoint (V(R) \ {x, y}) F)
    (hXbar : V(X) ∩ S.Ω.bar ⊆ {a}) (hIbar : V(I) ∩ S.Ω.bar ⊆ {b})
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) :
    IsBump S (subgraphUnion S.G (subgraphUnion S.G X R) I) a b := by
  refine bump_of_joined_sections hX hR hI ?_ ?_ hXI hXbar hIbar ?_ ha hb
  · intro z hz
    exact (exposure_meets_frame_at_ends hRint hz.2 (hXF hz.1)).resolve_right fun e =>
      Set.disjoint_left.mp hXI (e ▸ hz.1) hI.left_mem
  · intro z hz
    exact (exposure_meets_frame_at_ends hRint hz.1 (hIF hz.2)).resolve_left fun e =>
      Set.disjoint_left.mp hXI hX.right_mem (e ▸ hz.2)
  · exact fun _ hz => exposure_meets_frame_at_ends hRint hz.1 (hΩ hz.2)

private theorem exposure_joins_disjoint {F : Set V} {X Y R Q I J : Graph V E}
    {a b x x' y y' c d : V}
    (hX : IsGraphPathWithEnds S.G X a x) (hY : IsGraphPathWithEnds S.G Y b x')
    (hI : IsGraphPathWithEnds S.G I y c) (hJ : IsGraphPathWithEnds S.G J y' d)
    (hXF : V(X) ⊆ F) (hYF : V(Y) ⊆ F) (hIF : V(I) ⊆ F) (hJF : V(J) ⊆ F)
    (hXY : Disjoint V(X) V(Y)) (hIJ : Disjoint V(I) V(J))
    (hXJ : Disjoint V(X) V(J)) (hIY : Disjoint V(I) V(Y))
    (hRQ : Disjoint V(R) V(Q)) (hRint : Disjoint (V(R) \ {x, y}) F)
    (hQint : Disjoint (V(Q) \ {x', y'}) F) :
    Disjoint V(subgraphUnion S.G (subgraphUnion S.G X R) I)
      V(subgraphUnion S.G (subgraphUnion S.G Y Q) J) := by
  change Disjoint (V(X) ∪ V(R) ∪ V(I)) (V(Y) ∪ V(Q) ∪ V(J))
  refine ((hXY.union_right ?_).union_right hXJ).union_left
    (((?_ : Disjoint V(R) V(Y)).union_right hRQ).union_right ?_) |>.union_left
    ((hIY.union_right ?_).union_right hIJ)
  · exact (exposure_disjoint_of_ends hQint hXF (fun hz => Set.disjoint_left.mp hXY hz hY.right_mem)
      (fun hz => Set.disjoint_left.mp hXJ hz hJ.left_mem)).symm
  · exact exposure_disjoint_of_ends hRint hYF (fun hz => Set.disjoint_left.mp hXY hX.right_mem hz)
      (fun hz => Set.disjoint_left.mp hIY hI.left_mem hz)
  · exact exposure_disjoint_of_ends hRint hJF (fun hz => Set.disjoint_left.mp hXJ hX.right_mem hz)
      (fun hz => Set.disjoint_left.mp hIJ hI.left_mem hz)
  · exact (exposure_disjoint_of_ends hQint hIF (fun hz => Set.disjoint_left.mp hIY hz hY.right_mem)
      (fun hz => Set.disjoint_left.mp hIJ hz hJ.left_mem)).symm

theorem separated_doublecross_of_free_connector
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {A B C D K : Graph V E} {a b c d e f g h x y : V}
    (horder : Ω.IsClockwiseSeq [a, b, c, d, e, f, g, h])
    (hA : IsBump S A a c) (hB : IsBump S B b d) (hC : IsBump S C e g) (hD : IsBump S D f h)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D))
    (hK : IsGraphPathWithEnds S.G K x y)
    (hx : x ∈ (V(A) ∪ closedSocietyInterval Ω h b) \ {b, c, h})
    (hy : y ∈ (V(C) ∪ closedSocietyInterval Ω d f) \ {d, g, f})
    (hKA : Disjoint (V(K) \ {x, y}) V(A)) (hKB : Disjoint (V(K) \ {x, y}) V(B))
    (hKC : Disjoint (V(K) \ {x, y}) V(C)) (hKD : Disjoint (V(K) \ {x, y}) V(D)) :
    HasSeparatedDoublecross S := by
  refine ⟨Ω, ![a, b, e, f], ![c, d, g, h], ![A, B, C, D], K, x, y, hΩ, horder,
    ?_, pairwise_four_paths hAB hAC hAD hBC hBD hCD, hK, hx, hy, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  · apply disjoint_iUnion_right.mpr
    intro i
    fin_cases i
    · exact hKA
    · exact hKB
    · exact hKC
    · exact hKD

private theorem Leap.clockwise_mixed_feet {k : ℕ} (L : Leap S k)
    {i j t l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjl : j < l) (hit : i < t) (htl : t < l) :
    S.Ω.IsClockwiseSeq [L.left 0, L.left i, L.left j, L.left l,
      L.right 0, L.right l, L.right t, L.right i] :=
  clockwise_map_of_increasing L.clockwise
    (I := [leapLeft 0, leapLeft i, leapLeft j, leapLeft l,
      leapRight 0, leapRight l, leapRight t, leapRight i])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have hbound := l.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi.ne',
        Leap.right_val (hi.trans hit).ne', Leap.right_val (hi.trans (hit.trans htl)).ne', Fin.val_zero] at *
      omega))

private theorem split_towards_foot {P : Graph V E} {a b y : V}
    (hP : IsBump S P a b) (hy : y ∈ V(P)) (hne : y ≠ b) :
    ∃ I K : Graph V E, IsGraphPathWithEnds P I y a ∧ IsGraphPathWithEnds P K y b ∧
      V(K) ∩ V(I) ⊆ {y} ∧ V(I) ∩ S.Ω.bar ⊆ {a} := by
  obtain ⟨I, K, hI, _, hIp, hKp, _, hIK, _⟩ := hP.1.1.exists_split_at hy
  refine ⟨I, K, hIp.symm, hKp, fun _ hz => hIK ▸ ⟨hz.2, hz.1⟩, ?_⟩
  intro z hz
  rcases hP.2 ⟨hI.vertexSet_mono hz.1, hz.2⟩ with e | rfl
  · exact e
  · exact (hne (show z ∈ ({y} : Set V) from hIK ▸ ⟨hz.1, hKp.right_mem⟩).symm).elim

/-- Two exposures into distinct middle bumps give a separated doublecross
when they can extend to opposite sides of the orderly transaction. In
particular, this applies whenever either middle contact is interior. -/
theorem Leap.separated_doublecross_of_opposite_middle_contacts {k : ℕ} (L : Leap S k)
    {i j t l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjl : j < l) (hit : i < t) (htl : t < l)
    (hjt : j ≠ t) {X Y R Q : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) x')
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRQ : Disjoint V(R) V(Q)) (hy : y ∈ V(L.path j)) (hy' : y' ∈ V(L.path t))
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hside : (y ≠ L.left j ∧ y' ≠ L.right t) ∨ (y ≠ L.right j ∧ y' ≠ L.left t)) :
    HasSeparatedDoublecross S := by
  let F : Set V := S.Ω.bar ∪ ⋃ r, V(L.path r)
  have in_frame {r : Fin (k + 1)} : V(L.path r) ⊆ F :=
    fun _ hz => Or.inr (mem_iUnion.mpr ⟨r, hz⟩)
  have hj := hi.trans hij
  have ht := hi.trans hit
  have hl := hj.trans hjl
  have h0j := L.disjoint hj.ne
  have h0t := L.disjoint ht.ne
  have hjt' := L.disjoint hjt
  have hx := hX.le.vertexSet_mono hX.right_mem
  have hx' := hY.le.vertexSet_mono hY.right_mem
  have hXS := hX.mono (L.bump 0).1.1.le
  have hYS := hY.mono (L.bump 0).1.1.le
  have hXbar := terminal_section_boundary (L.bump 0) hX.le hY.left_mem hXY
  have hYbar := terminal_section_boundary (swap_bump (L.bump 0)) hY.le hX.left_mem hXY.symm
  have hcrossfoot {z : V} (hz : z ∈ V(L.path 0)) : y ≠ z := fun e =>
    Set.disjoint_left.mp h0j (e.symm ▸ hz) hy
  have hexclude {r : Fin (k + 1)} (hrj : r ≠ j) {z : V} (hz : z ∈ V(L.path r))
      {w : V} (hw : w ∈ V(L.path j)) : w ≠ z := fun e =>
    Set.disjoint_left.mp (L.disjoint hrj) (e.symm ▸ hz) hw
  have project (u v z : V) (I J K : Graph V E)
      (hI : IsGraphPathWithEnds (L.path j) I y u) (hJ : IsGraphPathWithEnds (L.path t) J y' v)
      (hK : IsGraphPathWithEnds (L.path j) K y z) (hKI : V(K) ∩ V(I) ⊆ {y})
      (hIbar : V(I) ∩ S.Ω.bar ⊆ {u}) (hJbar : V(J) ∩ S.Ω.bar ⊆ {v})
      (hu : u ∈ S.Ω.bar) (hv : v ∈ S.Ω.bar) :
      let A := subgraphUnion S.G (subgraphUnion S.G X R) I
      let B := subgraphUnion S.G (subgraphUnion S.G Y Q) J
      IsBump S A (L.left 0) u ∧ IsBump S B (L.right 0) v ∧ y ∈ V(A) ∧ Disjoint V(A) V(B) ∧
        Disjoint V(A) V(L.path i) ∧ Disjoint V(A) V(L.path l) ∧
        Disjoint V(B) V(L.path i) ∧ Disjoint V(B) V(L.path l) ∧
        Disjoint (V(K) \ {y, z}) V(A) ∧ Disjoint (V(K) \ {y, z}) V(B) ∧
        Disjoint (V(K) \ {y, z}) V(L.path i) ∧ Disjoint (V(K) \ {y, z}) V(L.path l) := by
    let A := subgraphUnion S.G (subgraphUnion S.G X R) I
    let B := subgraphUnion S.G (subgraphUnion S.G Y Q) J
    have hIS := hI.mono (L.bump j).1.1.le
    have hJS := hJ.mono (L.bump t).1.1.le
    have hXF := hX.le.vertexSet_mono.trans in_frame
    have hYF := hY.le.vertexSet_mono.trans in_frame
    have hIF := hI.le.vertexSet_mono.trans in_frame
    have hJF := hJ.le.vertexSet_mono.trans in_frame
    have hFA : IsBump S A (L.left 0) u :=
      exposure_join_isBump hXS hR hIS (h0j.mono hX.le.vertexSet_mono hI.le.vertexSet_mono)
        hXF hIF subset_union_left hRint hXbar hIbar (L.bump 0).1.2.2.1 hu
    have hFB : IsBump S B (L.right 0) v :=
      exposure_join_isBump hYS hQ hJS (h0t.mono hY.le.vertexSet_mono hJ.le.vertexSet_mono)
        hYF hJF subset_union_left hQint hYbar hJbar (L.bump 0).1.2.2.2 hv
    have hAB := exposure_joins_disjoint hXS hYS hIS hJS hXF hYF hIF hJF hXY
      (hjt'.mono hI.le.vertexSet_mono hJ.le.vertexSet_mono)
      (h0t.mono hX.le.vertexSet_mono hJ.le.vertexSet_mono)
      (h0j.symm.mono hI.le.vertexSet_mono hY.le.vertexSet_mono) hRQ hRint hQint
    have hAext {r : Fin (k + 1)} (hr : r ≠ 0) (hrj : r ≠ j) : Disjoint V(A) V(L.path r) :=
      (((L.disjoint hr.symm).mono_left hX.le.vertexSet_mono).union_left
        (exposure_disjoint_of_ends hRint in_frame (fun hz => Set.disjoint_left.mp (L.disjoint hr.symm) hx hz)
          (fun hz => Set.disjoint_left.mp (L.disjoint hrj.symm) hy hz))).union_left
        ((L.disjoint hrj.symm).mono_left hI.le.vertexSet_mono)
    have hBext {r : Fin (k + 1)} (hr : r ≠ 0) (hrt : r ≠ t) : Disjoint V(B) V(L.path r) :=
      (((L.disjoint hr.symm).mono_left hY.le.vertexSet_mono).union_left
        (exposure_disjoint_of_ends hQint in_frame (fun hz => Set.disjoint_left.mp (L.disjoint hr.symm) hx' hz)
          (fun hz => Set.disjoint_left.mp (L.disjoint hrt.symm) hy' hz))).union_left
        ((L.disjoint hrt.symm).mono_left hJ.le.vertexSet_mono)
    have hKP : V(K) \ {y, z} ⊆ V(L.path j) := sdiff_subset.trans hK.le.vertexSet_mono
    have hKF := hKP.trans in_frame
    have hKA : Disjoint (V(K) \ {y, z}) V(A) := by
      change Disjoint (V(K) \ {y, z}) (V(X) ∪ V(R) ∪ V(I))
      refine ((h0j.symm.mono hKP hX.le.vertexSet_mono).union_right ?_).union_right ?_
      · exact (exposure_disjoint_of_ends hRint hKF (fun h => Set.disjoint_left.mp h0j hx (hKP h))
          (fun h => h.2 (Or.inl rfl))).symm
      · exact Set.disjoint_left.mpr fun _ h h' => h.2 (Or.inl (hKI ⟨h.1, h'⟩))
    have hKB : Disjoint (V(K) \ {y, z}) V(B) := by
      change Disjoint (V(K) \ {y, z}) (V(Y) ∪ V(Q) ∪ V(J))
      refine ((h0j.symm.mono hKP hY.le.vertexSet_mono).union_right ?_).union_right
        (hjt'.mono hKP hJ.le.vertexSet_mono)
      exact (exposure_disjoint_of_ends hQint hKF (fun h => Set.disjoint_left.mp h0j hx' (hKP h))
        (fun h => Set.disjoint_left.mp hjt' (hKP h) hy')).symm
    exact ⟨hFA, hFB, Or.inl (Or.inr hR.right_mem), hAB,
      hAext hi.ne' hij.ne, hAext hl.ne' hjl.ne.symm, hBext hi.ne' hit.ne, hBext hl.ne' htl.ne.symm,
      hKA, hKB, (L.disjoint hij.ne.symm).mono_left hKP, (L.disjoint hjl.ne).mono_left hKP⟩
  rcases hside with hside | hside
  · obtain ⟨I, K, hI, hK, hKI, hIbar⟩ := split_towards_foot (swap_bump (L.bump j)) hy hside.1
    obtain ⟨J, _, hJ, _, _, hJbar⟩ := split_towards_foot (L.bump t) hy' hside.2
    obtain ⟨hA, hB, hyA, hAB, hAi, hAl, hBi, hBl, hKA, hKB, hKi, hKl⟩ :=
      project _ _ _ I J K hI hJ hK hKI hIbar hJbar (L.bump j).1.2.2.2 (L.bump t).1.2.2.1
    have hr := L.clockwise_mixed_feet hi hit htl hij hjl
    have horder := hr.append_comm
      (L₁ := [L.left 0, L.left i, L.left t, L.left l, L.right 0, L.right l])
      (L₂ := [L.right j, L.right i])
    have hzInt : L.left j ∈ S.Ω.interval (L.left i) (L.left l) :=
      S.Ω.mem_interval_of_lt (L.clockwise_mixed_feet hi hij hjl hit htl)
        (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    refine separated_doublecross_of_free_connector (Or.inl rfl) horder
      (swap_bump hA) (swap_bump (L.bump i)) (swap_bump hB) (L.bump l)
      hAi hAB hAl hBi.symm (L.disjoint (hij.trans hjl).ne) hBl (hK.mono (L.bump j).1.1.le)
      ⟨Or.inl hyA, ?_⟩ ⟨Or.inr (Or.inr hzInt), ?_⟩ hKA hKi hKB hKl
    · rintro (e | e | e)
      · exact hexclude hij.ne (L.bump i).1.1.right_mem hy e
      · exact hcrossfoot (L.bump 0).1.1.left_mem e
      · exact hexclude hjl.ne.symm (L.bump l).1.1.right_mem hy e
    · rintro (e | e | e)
      · exact hexclude hij.ne (L.bump i).1.1.left_mem (hK.le.vertexSet_mono hK.right_mem) e
      · exact hexclude hj.ne (L.bump 0).1.1.right_mem (hK.le.vertexSet_mono hK.right_mem) e
      · exact hexclude hjl.ne.symm (L.bump l).1.1.left_mem (hK.le.vertexSet_mono hK.right_mem) e
  · obtain ⟨I, K, hI, hK, hKI, hIbar⟩ := split_towards_foot (L.bump j) hy hside.1
    obtain ⟨J, _, hJ, _, _, hJbar⟩ := split_towards_foot (swap_bump (L.bump t)) hy' hside.2
    obtain ⟨hA, hB, hyA, hAB, hAi, hAl, hBi, hBl, hKA, hKB, hKi, hKl⟩ :=
      project _ _ _ I J K hI hJ hK hKI hIbar hJbar (L.bump j).1.2.2.1 (L.bump t).1.2.2.2
    have hr := clockwise_reverse _ (L.clockwise_mixed_feet hi hij hjl hit htl)
    change S.Ω.reverse.IsClockwiseSeq ([L.right i] ++
      [L.right t, L.right l, L.right 0, L.left l, L.left j, L.left i, L.left 0]) at hr
    have hzInt : L.right j ∈ S.Ω.reverse.interval (L.right i) (L.right l) :=
      S.Ω.reverse.mem_interval_of_lt (clockwise_reverse _ (L.clockwise_mixed_feet hi hit htl hij hjl))
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
    refine separated_doublecross_of_free_connector (Or.inr rfl) hr.append_comm
      (swap_bump hB) (swap_bump (L.bump l)) (swap_bump hA) (L.bump i)
      hBl hAB.symm hBi hAl.symm (L.disjoint (hij.trans hjl).ne.symm) hAi
      (hK.symm.mono (L.bump j).1.1.le) ⟨Or.inr (Or.inr hzInt), ?_⟩ ⟨Or.inl hyA, ?_⟩
      (by simpa only [pair_comm (L.right j) y] using hKB)
      (by simpa only [pair_comm (L.right j) y] using hKl)
      (by simpa only [pair_comm (L.right j) y] using hKA)
      (by simpa only [pair_comm (L.right j) y] using hKi)
    · rintro (e | e | e)
      · exact hexclude hjl.ne.symm (L.bump l).1.1.right_mem (hK.le.vertexSet_mono hK.right_mem) e
      · exact hexclude hj.ne (L.bump 0).1.1.right_mem (hK.le.vertexSet_mono hK.right_mem) e
      · exact hexclude hij.ne (L.bump i).1.1.right_mem (hK.le.vertexSet_mono hK.right_mem) e
    · rintro (e | e | e)
      · exact hexclude hjl.ne.symm (L.bump l).1.1.left_mem hy e
      · exact hcrossfoot (L.bump 0).1.1.left_mem e
      · exact hexclude hij.ne (L.bump i).1.1.left_mem hy e

private theorem exposure_prefix_isBump {X R : Graph V E} {a x y : V} {F : Set V}
    (hX : IsGraphPathWithEnds S.G X a x) (hR : IsGraphPathWithEnds S.G R x y)
    (hXF : V(X) ⊆ F) (hΩ : S.Ω.bar ⊆ F) (hRint : Disjoint (V(R) \ {x, y}) F)
    (hXbar : V(X) ∩ S.Ω.bar ⊆ {a}) (hyX : y ∉ V(X)) (ha : a ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar) :
    IsBump S (subgraphUnion S.G X R) a y := by
  have hmeet : V(X) ∩ V(R) = {x} := subset_antisymm (fun z hz =>
    (exposure_meets_frame_at_ends hRint hz.2 (hXF hz.1)).resolve_right (fun e => hyX (e ▸ hz.1)))
    (singleton_subset_iff.mpr ⟨hX.right_mem, hR.left_mem⟩)
  refine ⟨⟨hX.subgraphUnion hR hmeet, fun e => hyX (e ▸ hX.left_mem), ha, hy⟩, ?_⟩
  rintro z ⟨hz | hz, hzbar⟩
  · exact Or.inl (hXbar ⟨hz, hzbar⟩)
  · rcases exposure_meets_frame_at_ends hRint hz (hΩ hzbar) with rfl | rfl
    · exact Or.inl (hXbar ⟨hX.right_mem, hzbar⟩)
    · exact Or.inr rfl

private theorem gridlet_of_four_bumps
    {A B C D : Graph V E} {a b c d e f g h : V}
    (horder : S.Ω.IsClockwiseSeq [a, b, c, f, d, e, h, g])
    (hA : IsBump S A a e) (hB : IsBump S B b f) (hC : IsBump S C c g) (hD : IsBump S D d h)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D)) :
    HasGridlet S := by
  refine ⟨![a, b, c, d], ![e, f, g, h], ![A, B, C, D], Or.inl horder, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  · intro i j hij w hw
    exact (Set.disjoint_left.mp (pairwise_four_paths hAB hAC hAD hBC hBD hCD hij) hw.1 hw.2).elim

private theorem Leap.clockwise_two_left_feet {k : ℕ} (L : Leap S k)
    {i j t l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjt : j < t) (htl : t < l) :
    S.Ω.IsClockwiseSeq [L.left 0, L.left i, L.left j, L.left t, L.left l,
      L.right 0, L.right l, L.right i] :=
  clockwise_map_of_increasing L.clockwise
    (I := [leapLeft 0, leapLeft i, leapLeft j, leapLeft t, leapLeft l,
      leapRight 0, leapRight l, leapRight i])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have := l.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi.ne',
        Leap.right_val (hi.trans (hij.trans (hjt.trans htl))).ne', Fin.val_zero] at *
      omega))

private theorem Leap.clockwise_two_right_feet {k : ℕ} (L : Leap S k)
    {i j t l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjt : j < t) (htl : t < l) :
    S.Ω.IsClockwiseSeq [L.left 0, L.left i, L.left l, L.right 0,
      L.right l, L.right t, L.right j, L.right i] :=
  clockwise_map_of_increasing L.clockwise
    (I := [leapLeft 0, leapLeft i, leapLeft l, leapRight 0,
      leapRight l, leapRight t, leapRight j, leapRight i])
    (List.isChain_iff_pairwise.mp (by
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      have := l.isLt
      simp only [Fin.lt_def, Leap.left_val, Leap.right_zero, Leap.right_val hi.ne',
        Leap.right_val (hi.trans hij).ne', Leap.right_val (hi.trans (hij.trans hjt)).ne',
        Leap.right_val (hi.trans (hij.trans (hjt.trans htl))).ne', Fin.val_zero] at *
      omega))

private theorem Leap.obstruction_of_same_side_middle_feet {k : ℕ} (L : Leap S k)
    {i j t l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjl : j < l) (hit : i < t) (htl : t < l)
    (hjt : j ≠ t) {X Y R Q : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) x')
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRQ : Disjoint V(R) V(Q)) (hy : y ∈ V(L.path j)) (hy' : y' ∈ V(L.path t))
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hside : (y = L.left j ∧ y' = L.left t) ∨ (y = L.right j ∧ y' = L.right t)) :
    HasSocietyObstruction S := by
  let F : Set V := S.Ω.bar ∪ ⋃ r, V(L.path r)
  have in_frame {r : Fin (k + 1)} : V(L.path r) ⊆ F :=
    fun _ hz => Or.inr (mem_iUnion.mpr ⟨r, hz⟩)
  have hj := hi.trans hij
  have ht := hi.trans hit
  have hl := hj.trans hjl
  have hil := L.disjoint (hij.trans hjl).ne
  have h0j := L.disjoint hj.ne
  have h0t := L.disjoint ht.ne
  have hx := hX.le.vertexSet_mono hX.right_mem
  have hx' := hY.le.vertexSet_mono hY.right_mem
  have hXF := hX.le.vertexSet_mono.trans in_frame
  have hYF := hY.le.vertexSet_mono.trans in_frame
  have hyX : y ∉ V(X) := fun hz => Set.disjoint_left.mp h0j (hX.le.vertexSet_mono hz) hy
  have hy'Y : y' ∉ V(Y) := fun hz => Set.disjoint_left.mp h0t (hY.le.vertexSet_mono hz) hy'
  let A := subgraphUnion S.G X R
  let B := subgraphUnion S.G Y Q
  have hA (hybar : y ∈ S.Ω.bar) : IsBump S A (L.left 0) y :=
    exposure_prefix_isBump (hX.mono (L.bump 0).1.1.le) hR hXF subset_union_left hRint
      (terminal_section_boundary (L.bump 0) hX.le hY.left_mem hXY) hyX (L.bump 0).1.2.2.1 hybar
  have hB (hybar : y' ∈ S.Ω.bar) : IsBump S B (L.right 0) y' :=
    exposure_prefix_isBump (hY.mono (L.bump 0).1.1.le) hQ hYF subset_union_left hQint
      (terminal_section_boundary (swap_bump (L.bump 0)) hY.le hX.left_mem hXY.symm)
      hy'Y (L.bump 0).1.2.2.2 hybar
  have hAB : Disjoint V(A) V(B) :=
    (hXY.union_right (exposure_disjoint_of_ends hQint hXF (fun hz =>
      Set.disjoint_left.mp hXY hz hY.right_mem) (fun hz =>
      Set.disjoint_left.mp h0t (hX.le.vertexSet_mono hz) hy')).symm).union_left
      ((exposure_disjoint_of_ends hRint hYF (fun hz => Set.disjoint_left.mp hXY hX.right_mem hz)
        (fun hz => Set.disjoint_left.mp h0j (hY.le.vertexSet_mono hz) hy)).union_right hRQ)
  have hAext {r : Fin (k + 1)} (hr : r ≠ 0) (hrj : r ≠ j) : Disjoint V(A) V(L.path r) :=
    ((L.disjoint hr.symm).mono_left hX.le.vertexSet_mono).union_left
      (exposure_disjoint_of_ends hRint in_frame (fun hz => Set.disjoint_left.mp (L.disjoint hr.symm) hx hz)
        (fun hz => Set.disjoint_left.mp (L.disjoint hrj.symm) hy hz))
  have hBext {r : Fin (k + 1)} (hr : r ≠ 0) (hrt : r ≠ t) : Disjoint V(B) V(L.path r) :=
    ((L.disjoint hr.symm).mono_left hY.le.vertexSet_mono).union_left
      (exposure_disjoint_of_ends hQint in_frame (fun hz => Set.disjoint_left.mp (L.disjoint hr.symm) hx' hz)
        (fun hz => Set.disjoint_left.mp (L.disjoint hrt.symm) hy' hz))
  have hAown {z : V} : Disjoint (V(L.path j) \ {y, z}) V(A) :=
    ((h0j.symm.mono sdiff_subset hX.le.vertexSet_mono).union_right
      (exposure_disjoint_of_ends hRint (sdiff_subset.trans in_frame) (fun hz =>
        Set.disjoint_left.mp h0j hx hz.1) (fun hz => hz.2 (Or.inl rfl))).symm)
  have hBown {z : V} : Disjoint (V(L.path t) \ {z, y'}) V(B) :=
    ((h0t.symm.mono sdiff_subset hY.le.vertexSet_mono).union_right
      (exposure_disjoint_of_ends hQint (sdiff_subset.trans in_frame) (fun hz =>
        Set.disjoint_left.mp h0t hx' hz.1) (fun hz => hz.2 (Or.inr rfl))).symm)
  have hai := hAext hi.ne' hij.ne
  have hal := hAext hl.ne' hjl.ne.symm
  have hbi := hBext hi.ne' hit.ne
  have hbl := hBext hl.ne' htl.ne.symm
  rcases lt_or_gt_of_ne hjt with horder | horder
  · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hcc := L.clockwise_two_left_feet hi hij horder htl
      change S.Ω.IsClockwiseSeq ([L.left 0, L.left i, L.left j, L.left t, L.left l,
        L.right 0, L.right l] ++ [L.right i]) at hcc
      have hr := (L.clockwise_mixed_feet hi hit htl hit htl).append_comm
        (L₁ := [L.left 0, L.left i, L.left t, L.left l])
        (L₂ := [L.right 0, L.right l, L.right t, L.right i])
      have hInt : L.right t ∈ S.Ω.interval (L.right l) (L.left 0) :=
        S.Ω.mem_interval_of_lt hr (i₁ := 1) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
      refine Or.inr (Or.inr (Or.inr (separated_doublecross_of_free_connector (Or.inl rfl) hcc.append_comm
        (swap_bump (L.bump i)) (hA (L.bump j).1.2.2.1) (swap_bump (hB (L.bump t).1.2.2.1)) (L.bump l)
        hai.symm hbi.symm hil hAB hal hbl (L.bump t).1.1.symm
        ⟨Or.inr (Or.inr hInt), ?_⟩ ⟨Or.inl (Or.inr hQ.right_mem), ?_⟩
        ((L.disjoint hit.ne.symm).mono_left sdiff_subset) ((hAext ht.ne' hjt.symm).symm.mono_left sdiff_subset)
        hBown ((L.disjoint htl.ne).mono_left sdiff_subset))))
      · rintro (e | e | e)
        · exact Set.disjoint_left.mp h0t (e ▸ (L.bump 0).1.1.left_mem) (L.bump t).1.1.right_mem
        · exact Set.disjoint_left.mp (L.disjoint hit.ne) (e ▸ (L.bump i).1.1.left_mem) (L.bump t).1.1.right_mem
        · exact Set.disjoint_left.mp (L.disjoint htl.ne.symm) (e ▸ (L.bump l).1.1.right_mem) (L.bump t).1.1.right_mem
      · rintro (e | e | e)
        · exact Set.disjoint_left.mp (L.disjoint hjt) (e ▸ (L.bump j).1.1.left_mem) (L.bump t).1.1.left_mem
        · exact Set.disjoint_left.mp h0t (e ▸ (L.bump 0).1.1.right_mem) (L.bump t).1.1.left_mem
        · exact Set.disjoint_left.mp (L.disjoint htl.ne.symm) (e ▸ (L.bump l).1.1.left_mem) (L.bump t).1.1.left_mem
    · have hcc := L.clockwise_two_right_feet hi hij horder htl
      change S.Ω.IsClockwiseSeq ([L.left 0, L.left i, L.left l, L.right 0,
        L.right l, L.right t] ++ [L.right j, L.right i]) at hcc
      have hInt : L.left j ∈ S.Ω.interval (L.left i) (L.right 0) :=
        S.Ω.mem_interval_of_lt (L.clockwise_mixed_feet hi hij hjl hij hjl)
          (i₁ := 1) (i₂ := 2) (i₃ := 4) (by decide) (by decide) (by simp)
      refine Or.inr (Or.inr (Or.inr (separated_doublecross_of_free_connector (Or.inl rfl) hcc.append_comm
        (swap_bump (hA (L.bump j).1.2.2.2)) (swap_bump (L.bump i)) (L.bump l) (hB (L.bump t).1.2.2.2)
        hai hal hAB hil hbi.symm hbl.symm (L.bump j).1.1.symm
        ⟨Or.inl (Or.inr hR.right_mem), ?_⟩ ⟨Or.inr (Or.inr hInt), ?_⟩
        hAown ((L.disjoint hij.ne.symm).mono_left sdiff_subset) ((L.disjoint hjl.ne).mono_left sdiff_subset)
        ((hBext hj.ne' hjt).symm.mono_left sdiff_subset))))
      · rintro (e | e | e)
        · exact Set.disjoint_left.mp (L.disjoint hij.ne) (e ▸ (L.bump i).1.1.right_mem) (L.bump j).1.1.right_mem
        · exact Set.disjoint_left.mp h0j (e ▸ (L.bump 0).1.1.left_mem) (L.bump j).1.1.right_mem
        · exact Set.disjoint_left.mp (L.disjoint hjt.symm) (e ▸ (L.bump t).1.1.right_mem) (L.bump j).1.1.right_mem
      · rintro (e | e | e)
        · exact Set.disjoint_left.mp (L.disjoint hij.ne) (e ▸ (L.bump i).1.1.left_mem) (L.bump j).1.1.left_mem
        · exact Set.disjoint_left.mp (L.disjoint hjl.ne.symm) (e ▸ (L.bump l).1.1.right_mem) (L.bump j).1.1.left_mem
        · exact Set.disjoint_left.mp h0j (e ▸ (L.bump 0).1.1.right_mem) (L.bump j).1.1.left_mem
  · rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hcc := L.clockwise_two_left_feet hi hit horder hjl
      change S.Ω.IsClockwiseSeq ([L.left 0, L.left i, L.left t] ++
        [L.left j, L.left l, L.right 0, L.right l, L.right i]) at hcc
      exact Or.inr (Or.inr (Or.inl (gridlet_of_four_bumps hcc.append_comm
        (swap_bump (hA (L.bump j).1.2.2.1)) (L.bump l) (hB (L.bump t).1.2.2.1) (swap_bump (L.bump i))
        hal hAB hai hbl.symm hil.symm hbi)))
    · have hcc := L.clockwise_two_right_feet hi hit horder hjl
      change S.Ω.IsClockwiseSeq ([L.left 0, L.left i, L.left l, L.right 0, L.right l, L.right j] ++
        [L.right t, L.right i]) at hcc
      exact Or.inr (Or.inr (Or.inl (gridlet_of_four_bumps hcc.append_comm
        (swap_bump (hB (L.bump t).1.2.2.2)) (swap_bump (L.bump i)) (hA (L.bump j).1.2.2.2) (L.bump l)
        hbi hAB.symm hbl hai.symm hil hal)))

/-- Two disjoint ordered exposures into middle bumps give an obstruction.
The contacts may belong to the same bump, and either may be at a foot. -/
theorem Leap.obstruction_of_middle_bump_contacts {k : ℕ} (L : Leap S k)
    {i j t l : Fin (k + 1)} (hi : 0 < i) (hij : i < j) (hjl : j < l) (hit : i < t) (htl : t < l)
    {X Y R Q : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) x')
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRQ : Disjoint V(R) V(Q)) (hy : y ∈ V(L.path j)) (hy' : y' ∈ V(L.path t))
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r))) :
    HasSocietyObstruction S := by
  by_cases hjt : j = t
  · subst t
    exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_same_middle_contacts hi hij hjl hX hY hXY
      hR hQ hRQ hy hy' hRint hQint)))
  · have hside : ((y ≠ L.left j ∧ y' ≠ L.right t) ∨ (y ≠ L.right j ∧ y' ≠ L.left t)) ∨
        ((y = L.left j ∧ y' = L.left t) ∨ (y = L.right j ∧ y' = L.right t)) := by
      by_cases huy : y = L.left j
      · by_cases huy' : y' = L.left t
        · exact Or.inr (Or.inl ⟨huy, huy'⟩)
        · exact Or.inl (Or.inr ⟨huy.trans_ne (L.bump j).1.2.1, huy'⟩)
      · by_cases hvy' : y' = L.right t
        · by_cases hvy : y = L.right j
          · exact Or.inr (Or.inr ⟨hvy, hvy'⟩)
          · exact Or.inl (Or.inr ⟨hvy, hvy'.trans_ne (L.bump t).1.2.1.symm⟩)
        · exact Or.inl (Or.inl ⟨huy, hvy'⟩)
    rcases hside with h | h
    · exact Or.inr (Or.inr (Or.inr (L.separated_doublecross_of_opposite_middle_contacts hi hij hjl hit htl hjt
        hX hY hXY hR hQ hRQ hy hy' hRint hQint h)))
    · exact L.obstruction_of_same_side_middle_feet hi hij hjl hit htl hjt hX hY hXY hR hQ hRQ hy hy' hRint hQint h

/-- A boundary point strictly between two consecutive terms of a clockwise
list can be inserted between those terms. -/
theorem clockwise_insert_in_gap (Ω : CyclicPerm V) {p q z : V} {L : List V}
    (h : Ω.IsClockwiseSeq (p :: q :: L)) (hz : z ∈ Ω.interval p q) :
    Ω.IsClockwiseSeq (p :: z :: q :: L) := by
  let O : Set V := {w | w ∈ p :: q :: L}
  let M : Set V := insert z O
  have hp : p ∈ O := by simp [O]
  have hq : q ∈ O := by simp [O]
  have hO : O ⊆ Ω.bar := h.2.1
  have hzB := hz.1.1
  have hM : M ⊆ Ω.bar := fun w hw => (mem_insert_iff.mp hw).elim (fun e => e.symm ▸ hzB) (fun hw => hO hw)
  have hZ : z ∈ M := mem_insert _ _
  have hOM : O ⊆ M := subset_insert _ _
  have hpq : p ≠ q := fun e => (List.nodup_cons.mp h.1).1 (e.symm ▸ List.mem_cons_self)
  have hpq0 : Ω.FirstHitIn O p q := by
    have hmod : (0 + 1) % (p :: q :: L).length = 1 := Nat.mod_eq_of_lt (by simp)
    have hfirst := h.2.2 0 (by simp)
    simp only [hmod] at hfirst
    exact hfirst
  have hpq' := (Ω.firstHitIn_iff_disjoint_interval hO hp hq hpq).mp hpq0
  have hzO : z ∉ O := fun hw => Set.disjoint_left.mp hpq' hz hw
  have hpz : Ω.FirstHitIn M p z := by
    have hne : p ≠ z := fun e => Ω.not_mem_interval_left p q (e.symm ▸ hz)
    apply (Ω.firstHitIn_iff_disjoint_interval hM (hOM hp) hZ hne).mpr
    exact disjoint_insert_right.mpr ⟨Ω.not_mem_interval_right p z,
      hpq'.mono_left (Ω.interval_subset_interval_left hz)⟩
  have hzq : Ω.FirstHitIn M z q := by
    have hne : z ≠ q := fun e => Ω.not_mem_interval_right p q (e ▸ hz)
    apply (Ω.firstHitIn_iff_disjoint_interval hM hZ (hOM hq) hne).mpr
    exact disjoint_insert_right.mpr ⟨Ω.not_mem_interval_left z q,
      hpq'.mono_left (Ω.interval_subset_interval_right hz)⟩
  have ho {u v : V} (hu : u ∈ O) (hv : v ∈ O) (huv : u ≠ v) (hup : u ≠ p)
      (hf : Ω.FirstHitIn O u v) : Ω.FirstHitIn M u v := by
    have hd := (Ω.firstHitIn_iff_disjoint_interval hO hu hv huv).mp hf
    apply (Ω.firstHitIn_iff_disjoint_interval hM (hOM hu) (hOM hv) huv).mpr
    refine disjoint_insert_right.mpr ⟨fun hzi => hup ?_, hd⟩
    have huz : u ≠ z := fun e => Ω.not_mem_interval_left u v (e.symm ▸ hzi)
    have hhit := (Ω.firstHitIn_iff_disjoint_interval hM (hOM hu) hZ huz).mpr
      (disjoint_insert_right.mpr ⟨Ω.not_mem_interval_right u z,
        hd.mono_left (Ω.interval_subset_interval_left hzi)⟩)
    exact hhit.inj_left (hO hu) (hO hp) (hOM hu) (hOM hp) hpz
  have hNew : {w | w ∈ p :: z :: q :: L} = M := by
    ext w
    simp only [M, O, mem_ofPred_eq, mem_insert_iff, List.mem_cons]
    tauto
  refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun hw => hzO (List.mem_cons_of_mem _ hw),
    (List.nodup_cons.mp h.1).2⟩⟩, fun w hw => hM (hNew ▸ hw), ?_⟩
  · intro hpZ
    rcases List.mem_cons.mp hpZ with e | hqL
    · exact hzO (e ▸ hp)
    · exact (List.nodup_cons.mp h.1).1 hqL
  intro i hi
  rw [hNew]
  cases i with
  | zero =>
    have hm : (0 + 1) % (p :: z :: q :: L).length = 1 := Nat.mod_eq_of_lt (by simp)
    simpa only [hm, List.getElem_cons_zero, List.getElem_cons_succ] using hpz
  | succ m =>
    cases m with
    | zero =>
      have hm : (0 + 1 + 1) % (p :: z :: q :: L).length = 2 := Nat.mod_eq_of_lt (by simp)
      simpa only [hm, List.getElem_cons_zero, List.getElem_cons_succ] using hzq
    | succ n =>
      have hn : n + 1 < (p :: q :: L).length := by simp only [List.length_cons] at *; omega
      let n' := (n + 1 + 1) % (p :: q :: L).length
      have hn' : n' < (p :: q :: L).length := Nat.mod_lt _ (by simp)
      have hne : n + 1 ≠ n' := by
        by_cases hlt : n + 1 + 1 < (p :: q :: L).length
        · dsimp [n']
          simp only [List.length_cons] at hlt
          rw [Nat.mod_eq_of_lt hlt]
          omega
        · have he : n + 1 + 1 = (p :: q :: L).length := by omega
          simpa only [n', he, Nat.mod_self] using (Nat.succ_ne_zero n)
      have htail := ho (List.getElem_mem hn) (List.getElem_mem hn')
        (fun e => hne ((List.Nodup.getElem_inj_iff h.1).mp e))
        (fun e => Nat.succ_ne_zero n ((List.Nodup.getElem_inj_iff h.1).mp
          (show (p :: q :: L)[n + 1] = (p :: q :: L)[0] from e)))
        (h.2.2 (n + 1) hn)
      by_cases hlt : n + 1 + 1 < (p :: q :: L).length
      · have hlt' : n + 1 + 1 + 1 < (p :: z :: q :: L).length := by
          simp only [List.length_cons] at *
          omega
        dsimp [n'] at htail
        simp only [List.length_cons] at hlt hlt'
        simpa only [List.length_cons, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt',
          List.getElem_cons_succ] using htail
      · have he : n + 1 + 1 = (p :: q :: L).length := by omega
        have he' : n + 1 + 1 + 1 = (p :: z :: q :: L).length := by
          simp only [List.length_cons] at *
          omega
        dsimp [n'] at htail
        have hm : (n + 1 + 1) % (p :: q :: L).length = 0 := by simpa only [he] using Nat.mod_self _
        have hm' : (n + 1 + 1 + 1) % (p :: z :: q :: L).length = 0 := by
          simpa only [he'] using Nat.mod_self _
        simp only [List.length_cons] at hm hm'
        simpa only [List.length_cons, hm, hm', List.getElem_cons_succ, List.getElem_cons_zero] using htail

theorem clockwise_insert_between (Ω : CyclicPerm V) {p q z : V} {L M : List V}
    (h : Ω.IsClockwiseSeq (L ++ p :: q :: M)) (hz : z ∈ Ω.interval p q) :
    Ω.IsClockwiseSeq (L ++ p :: z :: q :: M) := by
  have hrot : Ω.IsClockwiseSeq (p :: q :: (M ++ L)) := by simpa only [List.cons_append] using h.append_comm
  exact (show Ω.IsClockwiseSeq ((p :: z :: q :: M) ++ L) from (clockwise_insert_in_gap Ω hrot hz)).append_comm

private theorem exposure_reverse_interval (Ω : CyclicPerm V) (a b : V) :
    Ω.reverse.interval a b = Ω.interval b a :=
  GraphMinor.GM14.interval_reverse Ω a b

private theorem neq_of_disjoint_vertices {A B : Graph V E} {x y : V}
    (h : Disjoint V(A) V(B)) (hx : x ∈ V(A)) (hy : y ∈ V(B)) : x ≠ y :=
  fun e => Set.disjoint_left.mp h hx (e.symm ▸ hy)

private theorem doublecross_of_opposite_boundary_bumps
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {A B I J K : Graph V E} {a b c d e f g h x y : V}
    (hclock : Ω.IsClockwiseSeq [a, b, c, d, e, f, g, h])
    (hA : IsBump S A a x) (hB : IsBump S B e y)
    (hI : IsBump S I b h) (hJ : IsBump S J c g) (hK : IsBump S K d f)
    (hAB : Disjoint V(A) V(B)) (hAI : Disjoint V(A) V(I)) (hAJ : Disjoint V(A) V(J))
    (hAK : Disjoint V(A) V(K)) (hBI : Disjoint V(B) V(I)) (hBJ : Disjoint V(B) V(J))
    (hBK : Disjoint V(B) V(K)) (hIJ : Disjoint V(I) V(J)) (hIK : Disjoint V(I) V(K))
    (hJK : Disjoint V(J) V(K))
    (hx : x ∈ Ω.interval f h) (hy : y ∈ Ω.interval b d) : HasSeparatedDoublecross S := by
  have hbc : c ∈ Ω.interval b d := Ω.mem_interval_of_lt hclock
    (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  have hfg : g ∈ Ω.interval f h := Ω.mem_interval_of_lt hclock
    (i₁ := 5) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp)
  have hcyc : Ω.IsClockwiseSeq [a, b, d, e, f, h] := hclock.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hcyc := clockwise_insert_between Ω (L := [a]) (M := [e, f, h]) hcyc hy
  have hcyc := clockwise_insert_between Ω (L := [a, b, y, d, e]) (M := []) hcyc hx
  have hcyc := hcyc.append_comm (L₁ := [a, b, y, d, e, f]) (L₂ := [x, h])
  refine separated_doublecross_of_free_connector hΩ hcyc (swap_bump hA) (swap_bump hI) (swap_bump hB) hK
    hAI hAB hAK hBI.symm hIK hBK hJ.1.1.symm ⟨Or.inr (Or.inr hfg), ?_⟩ ⟨Or.inr (Or.inr hbc), ?_⟩
    (hAJ.symm.mono_left sdiff_subset) (hIJ.symm.mono_left sdiff_subset)
    (hBJ.symm.mono_left sdiff_subset) (hJK.mono_left sdiff_subset)
  · rintro (eq | eq | eq)
    · exact neq_of_disjoint_vertices hIJ.symm hJ.1.1.right_mem hI.1.1.right_mem eq
    · exact neq_of_disjoint_vertices hAJ.symm hJ.1.1.right_mem hA.1.1.left_mem eq
    · exact neq_of_disjoint_vertices hJK hJ.1.1.right_mem hK.1.1.right_mem eq
  · rintro (eq | eq | eq)
    · exact neq_of_disjoint_vertices hIJ.symm hJ.1.1.left_mem hI.1.1.left_mem eq
    · exact neq_of_disjoint_vertices hBJ.symm hJ.1.1.left_mem hB.1.1.left_mem eq
    · exact neq_of_disjoint_vertices hJK hJ.1.1.left_mem hK.1.1.left_mem eq

private theorem obstruction_of_same_boundary_side_bumps
    {A B I J K : Graph V E} {a b c d e f g h x y : V}
    (hclock : S.Ω.IsClockwiseSeq [a, b, c, d, e, f, g, h])
    (hA : IsBump S A a x) (hB : IsBump S B e y)
    (hI : IsBump S I b h) (hJ : IsBump S J c g) (hK : IsBump S K d f)
    (hAB : Disjoint V(A) V(B)) (hAI : Disjoint V(A) V(I)) (hAJ : Disjoint V(A) V(J))
    (hAK : Disjoint V(A) V(K)) (hBI : Disjoint V(B) V(I)) (hBJ : Disjoint V(B) V(J))
    (hBK : Disjoint V(B) V(K)) (hIJ : Disjoint V(I) V(J)) (hIK : Disjoint V(I) V(K))
    (hJK : Disjoint V(J) V(K))
    (hx : x ∈ S.Ω.interval b d) (hy : y ∈ S.Ω.interval b d) : HasSocietyObstruction S := by
  have hbase : S.Ω.IsClockwiseSeq [a, b, d, e, f, h] := hclock.sublist (by
    repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hbase := clockwise_insert_between S.Ω (L := [a]) (M := [e, f, h]) hbase hx
  have hyx := neq_of_disjoint_vertices hAB.symm hB.1.1.right_mem hA.1.1.right_mem
  rw [S.Ω.interval_eq_union_of_mem hx] at hy
  rcases hy with (hy | he) | hy
  · have hcyc := clockwise_insert_between S.Ω (L := [a]) (M := [d, e, f, h]) hbase hy
    have hcyc := hcyc.append_comm (L₁ := [a, b, y]) (L₂ := [x, d, e, f, h])
    exact Or.inr (Or.inr (Or.inl (gridlet_of_four_bumps hcyc (swap_bump hA) hK hB (swap_bump hI)
      hAK hAB hAI hBK.symm hIK.symm hBI)))
  · exact (hyx he).elim
  · have hcyc := clockwise_insert_between S.Ω (L := [a, b]) (M := [e, f, h]) hbase hy
    have hc : c ∈ S.Ω.interval b d := S.Ω.mem_interval_of_lt hclock
      (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
    rw [S.Ω.interval_eq_union_of_mem hx] at hc
    rcases hc with (hc | he) | hc
    · have hrev := clockwise_reverse _ hcyc
      change S.Ω.reverse.IsClockwiseSeq ([h, f, e, d, y] ++ [x, b, a]) at hrev
      have hx_b_y : x ∈ S.Ω.interval b y := S.Ω.mem_interval_of_lt hcyc
        (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
      have hc' : c ∈ S.Ω.reverse.interval y b := by
        rw [exposure_reverse_interval]
        exact S.Ω.interval_subset_interval_left hx_b_y hc
      have hg' : g ∈ S.Ω.reverse.interval h e := by
        rw [exposure_reverse_interval]
        exact S.Ω.mem_interval_of_lt hclock (i₁ := 4) (i₂ := 6) (i₃ := 7)
          (by decide) (by decide) (by simp)
      refine Or.inr (Or.inr (Or.inr (separated_doublecross_of_free_connector (Or.inr rfl) hrev.append_comm
        (swap_bump hA) hI (swap_bump hK) hB hAI hAK hAB hIK hBI.symm hBK.symm hJ.1.1
        ⟨Or.inr (Or.inr hc'), ?_⟩ ⟨Or.inr (Or.inr hg'), ?_⟩
        (hAJ.symm.mono_left sdiff_subset) (hIJ.symm.mono_left sdiff_subset)
        (hJK.mono_left sdiff_subset) (hBJ.symm.mono_left sdiff_subset))))
      · rintro (eq | eq | eq)
        · exact neq_of_disjoint_vertices hIJ.symm hJ.1.1.left_mem hI.1.1.left_mem eq
        · exact neq_of_disjoint_vertices hAJ.symm hJ.1.1.left_mem hA.1.1.left_mem eq
        · exact neq_of_disjoint_vertices hBJ.symm hJ.1.1.left_mem hB.1.1.right_mem eq
      · rintro (eq | eq | eq)
        · exact neq_of_disjoint_vertices hIJ.symm hJ.1.1.right_mem hI.1.1.right_mem eq
        · exact neq_of_disjoint_vertices hJK hJ.1.1.right_mem hK.1.1.left_mem eq
        · exact neq_of_disjoint_vertices hBJ.symm hJ.1.1.right_mem hB.1.1.left_mem eq
    · exact (neq_of_disjoint_vertices hAJ.symm hJ.1.1.left_mem hA.1.1.right_mem he).elim
    · have hcyc := hcyc.append_comm (L₁ := [a, b, x, y, d, e, f]) (L₂ := [h])
      have hr := hclock.append_comm (L₁ := [a, b, c, d, e]) (L₂ := [f, g, h])
      have hg : g ∈ S.Ω.interval f a := S.Ω.mem_interval_of_lt hr
        (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
      refine Or.inr (Or.inr (Or.inr (separated_doublecross_of_free_connector (Or.inl rfl) hcyc
        (swap_bump hI) hA (swap_bump hB) hK hAI.symm hBI.symm hIK hAB hAK hBK hJ.1.1.symm
        ⟨Or.inr (Or.inr hg), ?_⟩ ⟨Or.inr (Or.inr hc), ?_⟩
        (hIJ.symm.mono_left sdiff_subset) (hAJ.symm.mono_left sdiff_subset)
        (hBJ.symm.mono_left sdiff_subset) (hJK.mono_left sdiff_subset))))
      · rintro (eq | eq | eq)
        · exact neq_of_disjoint_vertices hAJ.symm hJ.1.1.right_mem hA.1.1.left_mem eq
        · exact neq_of_disjoint_vertices hIJ.symm hJ.1.1.right_mem hI.1.1.left_mem eq
        · exact neq_of_disjoint_vertices hJK hJ.1.1.right_mem hK.1.1.right_mem eq
      · rintro (eq | eq | eq)
        · exact neq_of_disjoint_vertices hAJ.symm hJ.1.1.left_mem hA.1.1.right_mem eq
        · exact neq_of_disjoint_vertices hBJ.symm hJ.1.1.left_mem hB.1.1.left_mem eq
        · exact neq_of_disjoint_vertices hJK hJ.1.1.left_mem hK.1.1.left_mem eq

private theorem obstruction_of_central_boundary_bumps
    {A B I J K : Graph V E} {a b c d e f g h x y : V}
    (hclock : S.Ω.IsClockwiseSeq [a, b, c, d, e, f, g, h])
    (hA : IsBump S A a x) (hB : IsBump S B e y)
    (hI : IsBump S I b h) (hJ : IsBump S J c g) (hK : IsBump S K d f)
    (hAB : Disjoint V(A) V(B)) (hAI : Disjoint V(A) V(I)) (hAJ : Disjoint V(A) V(J))
    (hAK : Disjoint V(A) V(K)) (hBI : Disjoint V(B) V(I)) (hBJ : Disjoint V(B) V(J))
    (hBK : Disjoint V(B) V(K)) (hIJ : Disjoint V(I) V(J)) (hIK : Disjoint V(I) V(K))
    (hJK : Disjoint V(J) V(K))
    (hx : x ∈ S.Ω.interval b d ∨ x ∈ S.Ω.interval f h)
    (hy : y ∈ S.Ω.interval b d ∨ y ∈ S.Ω.interval f h) : HasSocietyObstruction S := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact obstruction_of_same_boundary_side_bumps hclock hA hB hI hJ hK
      hAB hAI hAJ hAK hBI hBJ hBK hIJ hIK hJK hx hy
  · have hr := clockwise_reverse _ hclock
    change S.Ω.reverse.IsClockwiseSeq ([h, g, f, e, d, c, b] ++ [a]) at hr
    apply Or.inr (Or.inr (Or.inr (doublecross_of_opposite_boundary_bumps (Or.inr rfl) hr.append_comm
      hA hB (swap_bump hI) (swap_bump hJ) (swap_bump hK) hAB hAI hAJ hAK hBI hBJ hBK hIJ hIK hJK ?_ ?_)))
    · simpa only [exposure_reverse_interval] using hx
    · simpa only [exposure_reverse_interval] using hy
  · exact Or.inr (Or.inr (Or.inr (doublecross_of_opposite_boundary_bumps (Or.inl rfl) hclock
      hA hB hI hJ hK hAB hAI hAJ hAK hBI hBJ hBK hIJ hIK hJK hx hy)))
  · have hr := hclock.append_comm (L₁ := [a, b, c, d]) (L₂ := [e, f, g, h])
    exact obstruction_of_same_boundary_side_bumps hr hB hA (swap_bump hK) (swap_bump hJ) (swap_bump hI)
      hAB.symm hBK hBJ hBI hAK hAJ hAI hJK.symm hIK.symm hIJ.symm hy hx


/-- Two disjoint, ordered central attachments give an obstruction if
their ends lie on middle bumps, or if some middle bump avoids both ends. -/
theorem Leap.obstruction_of_ordered_central_contacts_with_retained_bump
    {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    {X Y R Q : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) x')
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRQ : Disjoint V(R) V(Q))
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hy : y ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y ∈ V(L.path j))
    (hy' : y' ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y' ∈ V(L.path j))
    (hreserve : (¬ ((∃ j, 1 < j ∧ j < Fin.last k ∧ y ∈ V(L.path j)) ∧
        (∃ j, 1 < j ∧ j < Fin.last k ∧ y' ∈ V(L.path j)))) →
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y ∉ V(L.path j) ∧ y' ∉ V(L.path j)) :
    HasSocietyObstruction S := by
  let i : Fin (k + 1) := 1
  let l := Fin.last k
  let j₂ : Fin (k + 1) := ⟨2, by omega⟩
  let B := S.Ω.interval (L.left i) (L.left l) ∪ S.Ω.interval (L.right l) (L.right i)
  let U := ⋃ r, V(L.path r)
  let F := S.Ω.bar ∪ U
  let Middle := fun w => ∃ r, i < r ∧ r < l ∧ w ∈ V(L.path r)
  have hival : i.val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hi : 0 < i := by change 0 < i.val; omega
  have h2i : i < j₂ := by change i.val < 2; omega
  have h2l : j₂ < l := by simp [j₂, l, Fin.lt_def]; omega
  have hil := h2i.trans h2l
  have h0l := hi.trans hil
  have in_bumps {r : Fin (k + 1)} : V(L.path r) ⊆ U := fun _ h => mem_iUnion.mpr ⟨r, h⟩
  have in_frame {r : Fin (k + 1)} : V(L.path r) ⊆ F := in_bumps.trans subset_union_right
  have hbar : B ⊆ S.Ω.bar := fun _ h => h.elim (fun h => h.1.1) (fun h => h.1.1)
  have hbase := L.clockwise_mixed_feet hi h2i h2l h2i h2l
  have hsix : S.Ω.IsClockwiseSeq [L.left 0, L.left i, L.left l, L.right 0, L.right l, L.right i] :=
    hbase.sublist (by repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  let W : Set V := {w | w ∈ [L.left 0, L.left i, L.left l, L.right 0, L.right l, L.right i]}
  have hleft : S.Ω.FirstHitIn W (L.left i) (L.left l) := hsix.2.2 1 (by simp)
  have hright : S.Ω.FirstHitIn W (L.right l) (L.right i) := hsix.2.2 4 (by simp)
  have hdleft := (S.Ω.firstHitIn_iff_disjoint_interval hsix.2.1
    (show L.left i ∈ W by simp [W]) (show L.left l ∈ W by simp [W])
    (neq_of_disjoint_vertices (L.disjoint hil.ne) (L.bump i).1.1.left_mem (L.bump l).1.1.left_mem)).mp hleft
  have hdright := (S.Ω.firstHitIn_iff_disjoint_interval hsix.2.1
    (show L.right l ∈ W by simp [W]) (show L.right i ∈ W by simp [W])
    (neq_of_disjoint_vertices (L.disjoint hil.ne.symm) (L.bump l).1.1.right_mem (L.bump i).1.1.right_mem)).mp hright
  have hdBW : Disjoint B W := hdleft.union_left hdright
  have not_extreme {w : V} (hw : w ∈ B) {r : Fin (k + 1)} (hr : r = 0 ∨ r = i ∨ r = l) :
      w ∉ V(L.path r) := by
    intro hwP
    have hp := (L.bump r).2 ⟨hwP, hbar hw⟩
    apply Set.disjoint_left.mp hdBW hw
    rcases hr with rfl | rfl | rfl <;> rcases hp with rfl | rfl <;> simp [W]
  have outside {w : V} (hw : w ∈ B ∨ Middle w) (hwM : ¬ Middle w) : w ∉ U := by
    intro hwU
    have hwB := hw.resolve_right hwM
    obtain ⟨r, hwP⟩ := mem_iUnion.mp hwU
    by_cases hr : r = 0 ∨ r = i ∨ r = l
    · exact not_extreme hwB hr hwP
    · apply hwM
      have hr0 := Fin.val_ne_of_ne (fun e => hr (Or.inl e))
      have hri := Fin.val_ne_of_ne (fun e => hr (Or.inr (Or.inl e)))
      have hrl := Fin.val_ne_of_ne (fun e => hr (Or.inr (Or.inr e)))
      have hb := r.isLt
      change r.val ≠ 0 at hr0
      change r.val ≠ k at hrl
      refine ⟨r, ?_, ?_, hwP⟩
      · change i.val < r.val
        omega
      · change r.val < k
        omega
  by_cases hm : Middle y ∧ Middle y'
  · obtain ⟨⟨j, hij, hjl, h⟩, ⟨t, hit, htl, h'⟩⟩ := hm
    exact L.obstruction_of_middle_bump_contacts hi hij hjl hit htl hX hY hXY hR hQ hRQ h h' hRint hQint
  have hout : y ∉ U ∨ y' ∉ U := (not_and_or.mp hm).imp (outside hy) (outside hy')
  obtain ⟨j, hij, hjl, hJy, hJy'⟩ := hreserve hm
  let Retained := fun r => r = 0 ∨ r = i ∨ r = j ∨ r = l
  have project {w : V} (hw : w ∈ B ∨ Middle w) (hwj : w ∉ V(L.path j)) :
      ∃ (I : Graph V E) (v : V), IsGraphPathWithEnds S.G I w v ∧ V(I) ⊆ F ∧
        V(I) ∩ S.Ω.bar ⊆ {v} ∧ v ∈ B ∧ (∀ r, Retained r → Disjoint V(I) V(L.path r)) ∧
        V(I) ⊆ ({w} : Set V) ∪ U ∧ (w ∉ U → V(I) ⊆ {w}) := by
    by_cases hwM : Middle w
    · obtain ⟨t, hit, htl, hw⟩ := hwM
      have use_section {I : Graph V E} {v : V} (hI : IsGraphPathWithEnds (L.path t) I w v)
          (hIbar : V(I) ∩ S.Ω.bar ⊆ {v}) (hv : v ∈ B) :
          ∃ (I : Graph V E) (v : V), IsGraphPathWithEnds S.G I w v ∧ V(I) ⊆ F ∧
            V(I) ∩ S.Ω.bar ⊆ {v} ∧ v ∈ B ∧ (∀ r, Retained r → Disjoint V(I) V(L.path r)) ∧
            V(I) ⊆ ({w} : Set V) ∪ U ∧ (w ∉ U → V(I) ⊆ {w}) := by
        refine ⟨I, v, hI.mono (L.bump t).1.1.le, hI.le.vertexSet_mono.trans in_frame, hIbar, hv, ?_,
          hI.le.vertexSet_mono.trans (in_bumps.trans subset_union_right),
          fun h => (h (in_bumps hw)).elim⟩
        intro r hr
        apply (L.disjoint ?_).mono_left hI.le.vertexSet_mono
        rcases hr with rfl | rfl | rfl | rfl
        · exact (hi.trans hit).ne'
        · exact hit.ne'
        · exact fun e => hwj (e ▸ hw)
        · exact htl.ne
      have hc := L.clockwise_mixed_feet hi hit htl hit htl
      by_cases hv : w = L.right t
      · obtain ⟨I, _, hI, _, _, hIbar⟩ := split_towards_foot (swap_bump (L.bump t)) hw
          (hv.trans_ne (L.bump t).1.2.1.symm)
        exact use_section hI hIbar (Or.inr (S.Ω.mem_interval_of_lt hc
          (i₁ := 5) (i₂ := 6) (i₃ := 7) (by decide) (by decide) (by simp)))
      · obtain ⟨I, _, hI, _, _, hIbar⟩ := split_towards_foot (L.bump t) hw hv
        exact use_section hI hIbar (Or.inl (S.Ω.mem_interval_of_lt hc
          (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)))
    · have hwo := outside hw hwM
      have hwB := hw.resolve_right hwM
      let W : GraphWalk S.G w w := .nil (S.bar_subset (hbar hwB))
      let I := walkSubgraph W
      have hI : IsGraphPathWithEnds S.G I w w :=
        isGraphPathWithEnds_walkSubgraph (List.nodup_singleton w)
      have hVI : V(I) = {w} := by ext z; simp [I, W, vertexSet_walkSubgraph]
      refine ⟨I, w, hI, ?_, ?_, hwB, ?_, ?_, ?_⟩ <;> rw [hVI]
      · exact singleton_subset_iff.mpr (Or.inl (hbar hwB))
      · exact inter_subset_left
      · exact fun r _ => disjoint_singleton_left.mpr (fun h => hwo (in_bumps h))
      · exact subset_union_left
      · exact fun _ => subset_rfl
  obtain ⟨I, u, hI, hIF, hIbar, hu, hIret, hIU, hIout⟩ := project hy hJy
  obtain ⟨J, v, hJ, hJF, hJbar, hv, hJret, hJU, hJout⟩ := project hy' hJy'
  have hIJ : Disjoint V(I) V(J) := by
    have hyy : y ≠ y' := neq_of_disjoint_vertices hRQ hR.right_mem hQ.right_mem
    rcases hout with ho | ho
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      have he : z = y := hIout ho hz
      exact (hJU hz').elim (fun h => hyy (he.symm.trans h)) (fun h => ho (he ▸ h))
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      have he : z = y' := hJout ho hz'
      exact (hIU hz).elim (fun h => hyy (h.symm.trans he)) (fun h => ho (he ▸ h))
  let A := subgraphUnion S.G (subgraphUnion S.G X R) I
  let C := subgraphUnion S.G (subgraphUnion S.G Y Q) J
  have hXS := hX.mono (L.bump 0).1.1.le
  have hYS := hY.mono (L.bump 0).1.1.le
  have hXF := hX.le.vertexSet_mono.trans in_frame
  have hYF := hY.le.vertexSet_mono.trans in_frame
  have hI0 := hIret 0 (Or.inl rfl)
  have hJ0 := hJret 0 (Or.inl rfl)
  have hA : IsBump S A (L.left 0) u := exposure_join_isBump hXS hR hI
    (hI0.symm.mono_left hX.le.vertexSet_mono) hXF hIF subset_union_left hRint
    (terminal_section_boundary (L.bump 0) hX.le hY.left_mem hXY) hIbar (L.bump 0).1.2.2.1 (hbar hu)
  have hC : IsBump S C (L.right 0) v := exposure_join_isBump hYS hQ hJ
    (hJ0.symm.mono_left hY.le.vertexSet_mono) hYF hJF subset_union_left hQint
    (terminal_section_boundary (swap_bump (L.bump 0)) hY.le hX.left_mem hXY.symm)
    hJbar (L.bump 0).1.2.2.2 (hbar hv)
  have hAC : Disjoint V(A) V(C) := exposure_joins_disjoint hXS hYS hI hJ hXF hYF hIF hJF
    hXY hIJ (hJ0.symm.mono_left hX.le.vertexSet_mono) (hI0.mono_right hY.le.vertexSet_mono)
    hRQ hRint hQint
  have avoids_retained {T P N : Graph V E} {a b c d : V}
      (hT : IsGraphPathWithEnds (L.path 0) T a b) (hN : IsGraphPathWithEnds S.G N c d)
      (hP : Disjoint (V(P) \ {b, c}) F)
      (hNret : ∀ r, Retained r → Disjoint V(N) V(L.path r))
      {r : Fin (k + 1)} (hr0 : r ≠ 0) (hr : Retained r) :
      Disjoint V(subgraphUnion S.G (subgraphUnion S.G T P) N) V(L.path r) :=
    (((L.disjoint hr0.symm).mono_left hT.le.vertexSet_mono).union_left
      (exposure_disjoint_of_ends hP in_frame
        (fun h => Set.disjoint_left.mp (L.disjoint hr0.symm) (hT.le.vertexSet_mono hT.right_mem) h)
        (fun h => Set.disjoint_left.mp (hNret _ hr) hN.left_mem h))).union_left (hNret _ hr)
  have hAr {r : Fin (k + 1)} (hr0 : r ≠ 0) (hr : Retained r) : Disjoint V(A) V(L.path r) :=
    avoids_retained hX hI hRint hIret hr0 hr
  have hCr {r : Fin (k + 1)} (hr0 : r ≠ 0) (hr : Retained r) : Disjoint V(C) V(L.path r) :=
    avoids_retained hY hJ hQint hJret hr0 hr
  exact obstruction_of_central_boundary_bumps (L.clockwise_mixed_feet hi hij hjl hij hjl)
    hA hC (L.bump i) (L.bump j) (L.bump l) hAC
    (hAr hi.ne' (Or.inr (Or.inl rfl))) (hAr (hi.trans hij).ne' (Or.inr (Or.inr (Or.inl rfl))))
    (hAr h0l.ne' (Or.inr (Or.inr (Or.inr rfl))))
    (hCr hi.ne' (Or.inr (Or.inl rfl))) (hCr (hi.trans hij).ne' (Or.inr (Or.inr (Or.inl rfl))))
    (hCr h0l.ne' (Or.inr (Or.inr (Or.inr rfl))))
    (L.disjoint hij.ne) (L.disjoint hil.ne) (L.disjoint hjl.ne) hu hv

/-- A leap of length at least four supplies a retained middle bump
whenever either of the two ordered attachments lands off the middle bumps. -/
theorem Leap.obstruction_of_ordered_central_contacts {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    {X Y R Q : Graph V E} {x x' y y' : V}
    (hX : IsGraphPathWithEnds (L.path 0) X (L.left 0) x)
    (hY : IsGraphPathWithEnds (L.path 0) Y (L.right 0) x')
    (hXY : Disjoint V(X) V(Y))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRQ : Disjoint V(R) V(Q))
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hy : y ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y ∈ V(L.path j))
    (hy' : y' ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y' ∈ V(L.path j)) :
    HasSocietyObstruction S := by
  apply L.obstruction_of_ordered_central_contacts_with_retained_bump (by omega)
    hX hY hXY hR hQ hRQ hRint hQint hy hy'
  intro h
  let j₂ : Fin (k + 1) := ⟨2, by omega⟩
  let j₃ : Fin (k + 1) := ⟨3, by omega⟩
  have h₁ : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂ : 1 < j₂ ∧ j₂ < Fin.last k := by simp only [Fin.lt_def, h₁, j₂, Fin.val_last]; omega
  have h₃ : 1 < j₃ ∧ j₃ < Fin.last k := by simp only [Fin.lt_def, h₁, j₃, Fin.val_last]; omega
  have chooseBump (w : V) : ∃ j, 1 < j ∧ j < Fin.last k ∧ w ∉ V(L.path j) := by
    by_cases hw : w ∈ V(L.path j₂)
    · have hne : j₂ ≠ j₃ := fun e => (by decide : (2 : ℕ) ≠ 3) (congrArg Fin.val e)
      exact ⟨j₃, h₃.1, h₃.2, disjoint_left.mp (L.disjoint hne) hw⟩
    · exact ⟨j₂, h₂.1, h₂.2, hw⟩
  rcases not_and_or.mp h with hy | hy'
  · obtain ⟨j, hi, hj, hn⟩ := chooseBump y'
    exact ⟨j, hi, hj, fun h => hy ⟨j, hi, hj, h⟩, hn⟩
  · obtain ⟨j, hi, hj, hn⟩ := chooseBump y
    exact ⟨j, hi, hj, hn, fun h => hy' ⟨j, hi, hj, h⟩⟩

/-- For a leap of length at least four in an obstruction-free society,
every two exposure paths to the middle region intersect. -/
theorem Leap.not_disjoint_central_contacts {k : ℕ} (L : Leap S k) (hk : 4 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {R Q : Graph V E} {x x' y y' : V}
    (hx : x ∈ V(L.path 0)) (hx' : x' ∈ V(L.path 0))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hy : y ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y ∈ V(L.path j))
    (hy' : y' ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y' ∈ V(L.path j)) : ¬ Disjoint V(R) V(Q) := by
  intro hd
  have hne := neq_of_disjoint_vertices hd hR.left_mem hQ.left_mem
  obtain ⟨X, Y, _, u, v, huv, hX, hY, _, hXY, _, _⟩ :=
    path_sections_at_distinct_vertices (L.bump 0).1.1 hx hx' hne
  apply hno
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact L.obstruction_of_ordered_central_contacts hk hX.symm hY.symm hXY hR hQ hd hRint hQint hy hy'
  · exact L.obstruction_of_ordered_central_contacts hk hY.symm hX.symm hXY.symm hQ hR hd.symm hQint hRint hy' hy

/-- The same disjointness exclusion holds with three ordinary bumps
when the middle bump avoids both attachment ends. -/
theorem Leap.not_disjoint_central_contacts_of_retained_bump {k : ℕ} (L : Leap S k) (hk : 3 ≤ k)
    (hno : ¬ HasSocietyObstruction S) {R Q : Graph V E} {x x' y y' : V}
    (hx : x ∈ V(L.path 0)) (hx' : x' ∈ V(L.path 0))
    (hR : IsGraphPathWithEnds S.G R x y) (hQ : IsGraphPathWithEnds S.G Q x' y')
    (hRint : Disjoint (V(R) \ {x, y}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hQint : Disjoint (V(Q) \ {x', y'}) (S.Ω.bar ∪ ⋃ r, V(L.path r)))
    (hy : y ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y ∈ V(L.path j))
    (hy' : y' ∈ S.Ω.interval (L.left 1) (L.left (Fin.last k)) ∪
        S.Ω.interval (L.right (Fin.last k)) (L.right 1) ∨
      ∃ j, 1 < j ∧ j < Fin.last k ∧ y' ∈ V(L.path j))
    {j : Fin (k + 1)} (h₁j : 1 < j) (hjk : j < Fin.last k)
    (hjy : y ∉ V(L.path j)) (hjy' : y' ∉ V(L.path j)) : ¬ Disjoint V(R) V(Q) := by
  intro hd
  have hne := neq_of_disjoint_vertices hd hR.left_mem hQ.left_mem
  obtain ⟨X, Y, _, u, v, huv, hX, hY, _, hXY, _, _⟩ :=
    path_sections_at_distinct_vertices (L.bump 0).1.1 hx hx' hne
  apply hno
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact L.obstruction_of_ordered_central_contacts_with_retained_bump hk hX.symm hY.symm hXY
      hR hQ hd hRint hQint hy hy' (fun _ => ⟨j, h₁j, hjk, hjy, hjy'⟩)
  · exact L.obstruction_of_ordered_central_contacts_with_retained_bump hk hY.symm hX.symm hXY.symm
      hQ hR hd.symm hQint hRint hy' hy (fun _ => ⟨j, h₁j, hjk, hjy', hjy⟩)

end Paper2.ExtKNTW18Leaps
