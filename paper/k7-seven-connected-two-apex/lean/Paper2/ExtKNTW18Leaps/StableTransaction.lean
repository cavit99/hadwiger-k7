module

public import Paper2.ExtKNTW18Leaps.SourceSlide
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.PlanarNests
import GraphMinor.GM11.Section4b
public import Mathlib.Combinatorics.Graph.Simple

/-! Stable attachments of an ordered linkage, as used in the proper
rerouting argument of KNTW, *K₆ minors in 6-connected graphs of bounded
tree-width*, Lemma 2.1, and *K₆ minors in large 6-connected graphs*, Lemma
4.7. Vertices of the frame outside the spokes have singleton classes.
The score counts stable vertices outside the frame. -/

@[expose] public section

namespace Paper2.ExtKNTW18Leaps.OrderedLinkage

open Set Graph GraphMinor.Surface GraphMinor.GM09 Classical

variable {V E : Type} {G : Graph V E} {A B : Set V} {n : ℕ}
variable {R R' : OrderedLinkage G A B n}

/-- Frame vertices belong to the same class if they are equal or on the
same spoke. -/
def SameClass (R : OrderedLinkage G A B n) (x y : V) : Prop :=
  x = y ∨ ∃ i, x ∈ range (R.vertex i) ∧ y ∈ range (R.vertex i)

private theorem sameClass_comm {x y : V} : R.SameClass x y ↔ R.SameClass y x := by
  simp only [SameClass, eq_comm, and_comm]

/-- A vertex off the frame can reach an attachment (a) by an off-frame
walk followed by an edge to (a). -/
def Attaches (R : OrderedLinkage G A B n) (x a : V) : Prop :=
  a ∈ R.frame ∧ ∃ y, ∃ W : GraphWalk G x y,
    (∀ z ∈ W.support, z ∉ R.frame) ∧ G.Adj y a

/-- A stable off-frame vertex has attachments in distinct frame classes. -/
def StableOutside (R : OrderedLinkage G A B n) : Set V :=
  {x | ∃ a b, R.Attaches x a ∧ R.Attaches x b ∧ ¬ R.SameClass a b}

/-- A frame vertex can attach to a stable component or be incident with
an edge across distinct frame classes. -/
def IsStableAttachment (R : OrderedLinkage G A B n) (a : V) : Prop :=
  a ∈ R.frame ∧ ∃ b ∈ R.frame, ¬ R.SameClass a b ∧
    (G.Adj a b ∨ ∃ x, R.Attaches x a ∧ R.Attaches x b)

private theorem Attaches.offFrame {x a : V} (h : R.Attaches x a) : x ∉ R.frame := by
  obtain ⟨_, _, W, hW, _⟩ := h
  exact hW x W.start_mem_support

private theorem Attaches.prepend {u x a : V} (h : R.Attaches x a)
    (U : GraphWalk G u x) (hU : ∀ v ∈ U.support, v ∉ R.frame) :
    R.Attaches u a := by
  obtain ⟨ha, y, W, hW, hadj⟩ := h
  refine ⟨ha, y, U.append W, ?_, hadj⟩
  intro v hv
  rcases (GraphWalk.mem_support_append U W).mp hv with hv | hv
  · exact hU v hv
  · exact hW v hv

private theorem stable_prepend {x y : V} (hy : y ∈ R.StableOutside)
    (U : GraphWalk G x y) (hU : ∀ v ∈ U.support, v ∉ R.frame) :
    x ∈ R.StableOutside := by
  obtain ⟨a, b, ha, hb, hn⟩ := hy
  exact ⟨a, b, ha.prepend U hU, hb.prepend U hU, hn⟩

private theorem stable_offFrame {x : V} (hx : x ∈ R.StableOutside) :
    x ∉ R.frame := by
  obtain ⟨_, _, ha, _, _⟩ := hx
  exact ha.offFrame

private theorem stable_of_mem_offWalk {x y z : V} (hx : x ∈ R.StableOutside)
    (W : GraphWalk G x y) (hW : ∀ v ∈ W.support, v ∉ R.frame)
    (hz : z ∈ W.support) : z ∈ R.StableOutside := by
  obtain ⟨U, T, he⟩ := W.exists_append_of_mem hz
  refine stable_prepend hx U.reverse (fun v hv => hW v ?_)
  rw [he, GraphWalk.mem_support_append]
  have hs : v ∈ U.support := by
    simpa only [GraphWalk.support_reverse, List.mem_reverse] using hv
  exact Or.inl hs

private theorem remains_offFrame {x : V} {Q : Graph V E}
    (hnew : R'.frame ⊆ R.frame ∪ V(Q))
    (hproper : ∀ z ∈ V(Q), z ∉ R.StableOutside)
    (hx : x ∈ R.StableOutside) : x ∉ R'.frame :=
  fun h => (hnew h).elim (stable_offFrame hx) (fun hz => hproper x hz hx)

private theorem attachment_transport {x a t : V} {Q : Graph V E}
    (hnew : R'.frame ⊆ R.frame ∪ V(Q))
    (hproper : ∀ z ∈ V(Q), z ∉ R.StableOutside)
    (hreturn : ∀ z ∈ R.frame, z ∉ R'.frame → R'.Attaches z t)
    (hx : x ∈ R.StableOutside) (ha : R.Attaches x a) :
    R'.Attaches x (if a ∈ R'.frame then a else t) := by
  classical
  obtain ⟨haF, y, W, hW, hy⟩ := ha
  have hW' : ∀ z ∈ W.support, z ∉ R'.frame :=
    fun z hz => remains_offFrame hnew hproper (stable_of_mem_offWalk hx W hW hz)
  by_cases ha' : a ∈ R'.frame
  · rw [ite_eq_left ha']
    exact ⟨ha', y, W, hW', hy⟩
  · rw [ite_eq_right ha']
    obtain ⟨e, he⟩ := hy
    let J : GraphWalk G y a := .cons he (.nil he.right_mem)
    refine (hreturn a haF ha').prepend (W.append J) ?_
    intro z hz
    rcases (GraphWalk.mem_support_append W J).mp hz with hz | hz
    · exact hW' z hz
    have hz' : z = y ∨ z = a := by simpa [J, GraphWalk.support] using hz
    rcases hz' with rfl | rfl
    · exact hW' z W.end_mem_support
    · exact ha'

/-- Stable off-frame vertices survive a proper rerouting. The map sends
any lost attachment to the retained vertex reached along the old spoke. -/
theorem stableOutside_mono_of_rerouting {Q : Graph V E} {t : V}
    (hnew : R'.frame ⊆ R.frame ∪ V(Q))
    (hproper : ∀ z ∈ V(Q), z ∉ R.StableOutside)
    (hreturn : ∀ z ∈ R.frame, z ∉ R'.frame → R'.Attaches z t)
    (hclasses : ∀ a ∈ R.frame, ∀ b ∈ R.frame, ¬ R.SameClass a b →
      ¬ R'.SameClass (if a ∈ R'.frame then a else t) (if b ∈ R'.frame then b else t)) :
    R.StableOutside ⊆ R'.StableOutside := by
  classical
  intro x hx
  obtain ⟨a, b, ha, hb, hn⟩ := hx
  have hs : x ∈ R.StableOutside := ⟨a, b, ha, hb, hn⟩
  exact ⟨_, _, attachment_transport hnew hproper hreturn hs ha,
    attachment_transport hnew hproper hreturn hs hb, hclasses a ha.1 b hb.1 hn⟩

/-- Under the same hypotheses, a stable attachment removed from the
old frame becomes a new stable off-frame vertex. -/
theorem stableOutside_of_removed_attachment {Q : Graph V E} {t x : V}
    (hnew : R'.frame ⊆ R.frame ∪ V(Q))
    (hproper : ∀ z ∈ V(Q), z ∉ R.StableOutside)
    (hreturn : ∀ z ∈ R.frame, z ∉ R'.frame → R'.Attaches z t)
    (hclasses : ∀ a ∈ R.frame, ∀ b ∈ R.frame, ¬ R.SameClass a b →
      ¬ R'.SameClass (if a ∈ R'.frame then a else t) (if b ∈ R'.frame then b else t))
    (hx : R.IsStableAttachment x) (hx' : x ∉ R'.frame) :
    x ∈ R'.StableOutside := by
  classical
  obtain ⟨hxF, b, hb, hn, hadj | ⟨y, hyx, hyb⟩⟩ := hx
  · have hb' : b ∈ R'.frame := by
      by_contra hb'
      exact hclasses x hxF b hb hn (by simp [hx', hb', SameClass])
    have hct : R'.Attaches x t := hreturn x hxF hx'
    obtain ⟨e, he⟩ := hadj
    refine ⟨t, b, hct, ⟨hb', x, .nil he.left_mem, ?_, ⟨e, he⟩⟩, ?_⟩
    · intro z hz
      have heq : z = x := by simpa using hz
      exact heq ▸ hx'
    · simpa [hx', hb'] using hclasses x hxF b hb hn
  · have hy : y ∈ R.StableOutside := ⟨x, b, hyx, hyb, hn⟩
    have hy' := stableOutside_mono_of_rerouting hnew hproper hreturn hclasses hy
    obtain ⟨_, w, W, hW, e, he⟩ := hyx
    let J : GraphWalk G w x := .cons he (.nil he.right_mem)
    have hL : ∀ z ∈ (W.append J).support, z ∉ R'.frame := by
      intro z hz
      rcases (GraphWalk.mem_support_append W J).mp hz with hz | hz
      · exact remains_offFrame hnew hproper (stable_of_mem_offWalk hy W hW hz)
      have hz' : z = w ∨ z = x := by simpa [J, GraphWalk.support] using hz
      rcases hz' with rfl | rfl
      · exact remains_offFrame hnew hproper (stable_of_mem_offWalk hy W hW W.end_mem_support)
      · exact hx'
    exact stable_prepend hy' (W.append J).reverse (fun z hz =>
      hL z (by simpa only [GraphWalk.support_reverse, List.mem_reverse] using hz))

private theorem same_class_trans
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {x y z : V} (hxy : R.SameClass x y) (hyz : R.SameClass y z) : R.SameClass x z := by
  rcases hxy with rfl | ⟨i, hi, p, hp⟩
  · exact hyz
  rcases hyz with rfl | ⟨j, ⟨q, hq⟩, hj⟩
  · exact Or.inr ⟨i, hi, ⟨p, hp⟩⟩
  have he : i = j := congrArg Sigma.fst
    (hinj (a₁ := ⟨i, p⟩) (a₂ := ⟨j, q⟩) (hp.trans hq.symm))
  exact Or.inr ⟨i, hi, he.symm ▸ hj⟩

private theorem attaches_of_reverse_walk {x a : V} (ha : a ∈ R.frame)
    (hx : x ∉ R.frame) (W : GraphWalk G a x) (hs : W.IsSimple)
    (hW : ∀ z ∈ W.support, z ∈ R.frame → z = a) :
    R.Attaches x a := by
  cases W with
  | nil h => exact (hx ha).elim
  | cons he Tail =>
    refine ⟨ha, _, Tail.reverse, ?_, ⟨_, he.symm⟩⟩
    intro z hz hzF
    have hzT : z ∈ Tail.support := by simpa only [GraphWalk.support_reverse, List.mem_reverse] using hz
    have heq := hW z (List.mem_cons_of_mem _ hzT) hzF
    exact (List.nodup_cons.mp hs).1 (heq ▸ hzT)

private theorem exists_indexed_segment
    {i : Fin n} (W : GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : W.support = List.ofFn (R.vertex i)) (hs : W.IsSimple)
    {p q : Fin (R.length i + 1)} (hpq : p ≤ q) :
    ∃ P : Graph V E, IsGraphPathWithEnds G P (R.vertex i p) (R.vertex i q) ∧
      (∀ z ∈ V(P), ∃ r : Fin (R.length i + 1), p ≤ r ∧ r ≤ q ∧ R.vertex i r = z) := by
  have hq : q.val < W.support.length := by rw [hW, List.length_ofFn]; exact q.isLt
  obtain ⟨P, _, hP, hPset⟩ := exists_subpath_of_support_indices hs hpq hq
  have ep : W.support[p.val]'(lt_of_le_of_lt (show p.val ≤ q.val from hpq) hq) =
      R.vertex i p := by
    simp only [hW, List.getElem_ofFn]
  have eq : W.support[q.val]'hq = R.vertex i q := by simp only [hW, List.getElem_ofFn]
  refine ⟨P, ep ▸ eq ▸ hP, fun z hz => ?_⟩
  rw [hPset] at hz
  obtain ⟨r, hr, hp, hq', he⟩ := hz
  have hr' : r < R.length i + 1 := by simpa only [hW, List.length_ofFn] using hr
  exact ⟨⟨r, hr'⟩, hp, hq', by simpa only [hW, List.getElem_ofFn] using he⟩

/-- Properly replacing an interval preserves the stable off-frame
vertices and adds every removed stable attachment to that set. The
replacement keeps all terminals on their indexed spokes. -/
theorem reroute_keeping_stable
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    {k : Fin n} {p q : Fin (R.length k + 1)} (hpq : p < q)
    {Q : Graph V E} (hQ : IsGraphPathWithEnds G Q (R.vertex k p) (R.vertex k q))
    (hclean : ∀ z ∈ V(Q), z ≠ R.vertex k p → z ≠ R.vertex k q → z ∉ R.frame)
    (hproper : ∀ z ∈ V(Q), z ∉ R.StableOutside) :
    ∃ (R' : OrderedLinkage G A B n) (mid : List V),
      List.ofFn (R'.vertex k) = (List.ofFn (R.vertex k)).take p.val ++
        mid ++ (List.ofFn (R.vertex k)).drop q.val ∧
      (∀ i, i ≠ k → List.ofFn (R'.vertex i) = List.ofFn (R.vertex i)) ∧
      (∀ z ∈ mid, z ∈ V(Q)) ∧ R'.frame ⊆ R.frame ∪ V(Q) ∧
      (∀ i, R'.vertex i 0 = R.vertex i 0 ∧
        R'.vertex i (Fin.last (R'.length i)) = R.vertex i (Fin.last (R.length i))) ∧
      (∀ i, ∃ T : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
        T.IsSimple ∧ T.support = List.ofFn (R'.vertex i)) ∧
      Function.Injective (fun r : (i : Fin n) × Fin (R'.length i + 1) => R'.vertex r.1 r.2) ∧
      R.StableOutside ⊆ R'.StableOutside ∧
      ∀ r, p < r → r < q → R.IsStableAttachment (R.vertex k r) → R.vertex k r ∈ R'.StableOutside := by
  obtain ⟨R', mid, horder, hother, hmid, hnew, hremove, hends, hwalk, hinj', _⟩ :=
    reroute_between W hW hinj hpq hQ hclean
  let t := R.vertex k q
  have ht : t ∈ R.frame := Or.inr (mem_iUnion.mpr ⟨k, mem_range_self q⟩)
  have ht' : t ∈ R'.frame := by
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨k, List.mem_ofFn.mp ?_⟩
    rw [horder]
    refine List.mem_append_right _ (List.mem_drop_iff_getElem.mpr ⟨0, ?_, ?_⟩)
    · simpa only [List.length_ofFn, Nat.add_zero, Nat.zero_add] using q.isLt
    · simp only [Nat.add_zero, List.getElem_ofFn, t]
  have vanished {z : V} (hz : z ∈ R.frame) (hn : z ∉ R'.frame) :
      ∃ r : Fin (R.length k + 1), p ≤ r ∧ r < q ∧ R.vertex k r = z := by
    rcases hz with hz | hz
    · exact (hn (Or.inl hz)).elim
    obtain ⟨i, r, rfl⟩ := mem_iUnion.mp hz
    have absent : R.vertex i r ∉ List.ofFn (R'.vertex i) :=
      fun hm => hn (Or.inr (mem_iUnion.mpr ⟨i, List.mem_ofFn.mp hm⟩))
    by_cases hi : i = k
    · subst i
      rw [horder] at absent
      refine ⟨r, ?_, ?_, rfl⟩
      · by_contra! h
        exact absent (List.mem_append_left _ (List.mem_append_left _
          (List.mem_take_iff_getElem.mpr ⟨r.val, by rw [List.length_ofFn]; omega,
            by simp only [List.getElem_ofFn]⟩)))
      · by_contra! h
        exact absent (List.mem_append_right _
          (List.mem_drop_iff_getElem.mpr ⟨r.val - q.val, by rw [List.length_ofFn]; omega, by
            have he : q.val + (r.val - q.val) = r.val := by omega
            simp only [he, List.getElem_ofFn]⟩))
    · exact (absent (hother i hi ▸ List.mem_ofFn.mpr ⟨r, rfl⟩)).elim
  have hreturn (z : V) (hz : z ∈ R.frame) (hn : z ∉ R'.frame) :
      R'.Attaches z t := by
    obtain ⟨r, hr, hrq, rfl⟩ := vanished hz hn
    have hs : (W k).IsSimple := by
      change (W k).support.Nodup
      rw [hW]
      exact List.nodup_ofFn.mpr fun x y he =>
        eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨k, x⟩) (a₂ := ⟨k, y⟩) he)).2
    obtain ⟨P, hP, hPset⟩ := exists_indexed_segment (W k) (hW k) hs hrq.le
    obtain ⟨hle, T, hTs, hTV, _⟩ := hP.symm
    obtain ⟨T', hT', _⟩ := T.exists_transfer (fun _ _ _ _ h => h.mono hle)
      (fun z hz => hle.vertexSet_mono (hTV.symm ▸ hz))
    have hTs' : T'.IsSimple := by
      change T'.support.Nodup
      rw [hT']
      exact hTs
    refine attaches_of_reverse_walk ht' hn T' hTs' ?_
    intro z hz hzF
    have hzP : z ∈ V(P) := hTV.symm ▸ hT' ▸ hz
    obtain ⟨j, hrj, hjq, rfl⟩ := hPset z hzP
    rcases hjq.lt_or_eq with hjq | rfl
    · rcases (hr.trans hrj).lt_or_eq with hpj | he
      · exact (hremove j hpj hjq hzF).elim
      · have hej : r = j := le_antisymm hrj (he ▸ hr)
        exact (hn (hej.symm ▸ hzF)).elim
    · rfl
  have conserve {z : V} {i : Fin n} (hz : z ∈ R.frame) (hi : z ∈ range (R'.vertex i)) :
      z ∈ range (R.vertex i) := by
    have hm := List.mem_ofFn.mpr hi
    by_cases hik : i = k
    · subst i
      rw [horder] at hm
      rcases List.mem_append.mp hm with hm' | hm'
      · rcases List.mem_append.mp hm' with hm'' | hm''
        · exact List.mem_ofFn.mp (List.take_subset _ _ hm'')
        · by_cases he : z = R.vertex k p
          · exact ⟨p, he.symm⟩
          · by_cases he' : z = R.vertex k q
            · exact ⟨q, he'.symm⟩
            · exact (hclean z (hmid z hm'') he he' hz).elim
      · exact List.mem_ofFn.mp (List.drop_subset _ _ hm')
    · exact List.mem_ofFn.mp (hother i hik ▸ hm)
  let f (z : V) := if z ∈ R'.frame then z else t
  have fold {z : V} (hz : z ∈ R.frame) : f z ∈ R.frame := by
    by_cases hz' : z ∈ R'.frame
    · simpa [f, hz'] using hz
    · simpa [f, hz'] using ht
  have related {z : V} (hz : z ∈ R.frame) : R.SameClass z (f z) := by
    by_cases hz' : z ∈ R'.frame
    · exact Or.inl (by simp [f, hz'])
    · obtain ⟨r, _, _, hr⟩ := vanished hz hz'
      exact Or.inr ⟨k, ⟨r, hr⟩, ⟨q, by simp [f, hz', t]⟩⟩
  have hclasses (a : V) (ha : a ∈ R.frame) (b : V) (hb : b ∈ R.frame)
      (hn : ¬ R.SameClass a b) : ¬ R'.SameClass (f a) (f b) := by
    intro hh
    have hab : R.SameClass (f a) (f b) := by
      rcases hh with he | ⟨i, hia, hib⟩
      · exact Or.inl he
      · exact Or.inr ⟨i, conserve (fold ha) hia, conserve (fold hb) hib⟩
    exact hn (same_class_trans hinj (same_class_trans hinj (related ha) hab)
      (sameClass_comm.mp (related hb)))
  exact ⟨R', mid, horder, hother, hmid, hnew, hends, hwalk, hinj',
    stableOutside_mono_of_rerouting hnew hproper hreturn hclasses,
    fun r hp hr h => stableOutside_of_removed_attachment hnew hproper hreturn hclasses h (hremove r hp hr)⟩

/-- A set smaller than the society's connectivity cannot separate an
undeleted vertex from the boundary. -/
theorem exists_walk_to_boundary {S : Society V E} {c : ℕ} (hc : S.IsKConnected c)
    {J : Set V} (hJ : J ⊆ V(S.G)) (hn : J.ncard < c) {x : V} (hx : x ∈ V(S.G))
    (hxJ : x ∉ J) :
    ∃ y ∈ S.Ω.bar, ∃ W : GraphWalk S.G x y, ∀ z ∈ W.support, z ∉ J := by
  by_contra! h
  have hs : ({x} : Set V) ⊆ V(S.G) := singleton_subset_iff.mpr hx
  obtain ⟨L, K, hLK, _, hL, hK, hi⟩ :=
    exists_graphSeparation_of_vertexSeparator hs S.bar_subset hJ
      (by simpa only [mem_singleton_iff, forall_eq] using h)
  apply hc J.ncard hn L K
  refine ⟨⟨hLK, hK⟩, le_of_eq (congrArg Set.ncard hi), ?_⟩
  intro he
  exact hxJ (hi ▸ ⟨hL (mem_singleton x), he.symm ▸ hx⟩)

private theorem Attaches.of_adj {x a : V} (hx : x ∉ R.frame) (ha : a ∈ R.frame)
    (hadj : G.Adj x a) : R.Attaches x a := by
  obtain ⟨e, he⟩ := hadj
  refine ⟨ha, x, .nil he.left_mem, ?_, ⟨e, he⟩⟩
  intro z hz
  have hz' : z = x := by simpa only [GraphWalk.support_nil, List.mem_singleton] using hz
  exact hz' ▸ hx

private theorem Attaches.prepend_adj {u x a : V} (h : R.Attaches x a)
    (hu : u ∉ R.frame) (hadj : G.Adj u x) : R.Attaches u a := by
  obtain ⟨e, he⟩ := hadj
  refine h.prepend (.cons he (.nil he.right_mem)) ?_
  intro z hz
  rcases (show z = u ∨ z = x by simpa only [GraphWalk.support_cons,
    GraphWalk.support_nil, List.mem_cons, List.mem_nil_iff, or_false] using hz) with hz' | hz'
  · exact hz' ▸ hu
  · exact hz' ▸ h.offFrame

private theorem Attaches.mem_graph {x a : V} (h : R.Attaches x a) : x ∈ V(G) := by
  obtain ⟨_, _, W, _, _⟩ := h
  cases W with
  | nil h => exact h
  | cons h _ => exact h.left_mem

private theorem ordered_mem_frame {i : Fin n} {p : Fin (R.length i + 1)} :
    R.vertex i p ∈ R.frame := Or.inr (mem_iUnion.mpr ⟨i, mem_range_self p⟩)

private theorem attaches_of_walk_to_frame {x y : V} (hx : x ∉ R.frame)
    (hy : y ∈ R.frame) (W : GraphWalk G x y) :
    ∃ a, R.Attaches x a ∧ a ∈ W.support := by
  induction W with
  | nil _ => exact (hx hy).elim
  | @cons x z y e he T ih =>
    by_cases hz : z ∈ R.frame
    · exact ⟨z, Attaches.of_adj hx hz ⟨e, he⟩, List.mem_cons_of_mem _ T.start_mem_support⟩
    · obtain ⟨a, ha, hm⟩ := ih hz hy
      exact ⟨a, ha.prepend_adj hx ⟨e, he⟩, List.mem_cons_of_mem _ hm⟩

private theorem two_attachments {S : Society V E} {R : OrderedLinkage S.G A B n}
    (hc : S.IsKConnected 3) (hbar : S.Ω.bar ⊆ A ∪ B)
    {x : V} (hx : x ∉ R.frame) (hxG : x ∈ V(S.G)) :
    ∃ a b, a ≠ b ∧ R.Attaches x a ∧ R.Attaches x b := by
  obtain ⟨y, hy, W, _⟩ := exists_walk_to_boundary hc (J := ∅) (empty_subset _) (by simp) hxG (by simp)
  obtain ⟨a, ha, _⟩ := attaches_of_walk_to_frame hx (Or.inl (hbar hy)) W
  have hAG : a ∈ V(S.G) := by
    obtain ⟨_, _, _, _, _, he⟩ := ha
    exact he.right_mem
  obtain ⟨z, hz, U, hU⟩ := exists_walk_to_boundary hc (J := {a})
    (singleton_subset_iff.mpr hAG) (by simp) hxG
    (fun h => hx (by rw [mem_singleton_iff.mp h]; exact ha.1))
  obtain ⟨b, hb, hbU⟩ := attaches_of_walk_to_frame hx (Or.inl (hbar hz)) U
  exact ⟨a, b, Ne.symm (fun heq => hU b hbU (mem_singleton_iff.mpr heq)), ha, hb⟩

private theorem stable_attachment_of_stable {x a : V}
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hx : x ∈ R.StableOutside) (ha : R.Attaches x a) : R.IsStableAttachment a := by
  obtain ⟨b, c, hb, hc, hbc⟩ := hx
  by_cases hab : R.SameClass a b
  · exact ⟨ha.1, c, hc.1, fun hac => hbc (same_class_trans hinj (sameClass_comm.mp hab) hac),
      Or.inr ⟨x, ha, hc⟩⟩
  · exact ⟨ha.1, b, hb.1, hab, Or.inr ⟨x, ha, hb⟩⟩

private theorem class_of_spoke {a : V} {i : Fin n} {p : Fin (R.length i + 1)}
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hsame : R.SameClass (R.vertex i p) a) : a ∈ range (R.vertex i) := by
  rcases hsame with h | ⟨j, q, hq⟩
  · exact ⟨p, h⟩
  obtain ⟨q, he⟩ := q
  have hij : i = j := congrArg Sigma.fst
    (hinj (a₁ := ⟨i, p⟩) (a₂ := ⟨j, q⟩) he.symm)
  exact hij.symm ▸ hq

private theorem all_attachments_on_spoke {x : V} {i : Fin n} {p : Fin (R.length i + 1)}
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hx : x ∉ R.StableOutside) (hp : R.Attaches x (R.vertex i p))
    {a : V} (ha : R.Attaches x a) : a ∈ range (R.vertex i) :=
  class_of_spoke hinj (Classical.byContradiction fun h => hx ⟨_, _, hp, ha, h⟩)

private theorem mem_closed_gap {m : ℕ} (mark : Fin (m + 1) → Prop)
    (hzero : mark 0) (hlast : mark (Fin.last m)) {p q : Fin (m + 1)}
    (hmark : ∀ r, p < r → r < q → ¬ mark r) :
    ∃ l u, mark l ∧ mark u ∧ l ≤ p ∧ q ≤ u ∧
      ∀ r, l < r → r < u → ¬ mark r := by
  classical
  let L := Finset.univ.filter (fun r => mark r ∧ r ≤ p)
  let U := Finset.univ.filter (fun r => mark r ∧ q ≤ r)
  have hL : L.Nonempty := ⟨0, by simp [L, hzero]⟩
  have hU : U.Nonempty := ⟨Fin.last m, by simp [U, hlast, Fin.le_last]⟩
  let l := L.max' hL
  let u := U.min' hU
  have hl : mark l ∧ l ≤ p := by simpa [l, L] using Finset.max'_mem L hL
  have hu : mark u ∧ q ≤ u := by simpa [u, U] using Finset.min'_mem U hU
  refine ⟨l, u, hl.1, hu.1, hl.2, hu.2, fun r hlr hru hr => ?_⟩
  by_cases hrp : r ≤ p
  · exact (not_le_of_gt hlr) (Finset.le_max' L r (by simp [L, hr, hrp]))
  by_cases hqr : q ≤ r
  · exact (not_le_of_gt hru) (Finset.min'_le U r (by simp [U, hr, hqr]))
  exact hmark r (lt_of_not_ge hrp) (lt_of_not_ge hqr) hr

private theorem walk_closed {J X : Set V}
    (hclosed : ∀ ⦃x y⦄, x ∈ X → G.Adj x y → y ∉ J → y ∈ X)
    {x y : V} (W : GraphWalk G x y) (hx : x ∈ X) (hW : ∀ z ∈ W.support, z ∉ J) :
    y ∈ X := by
  induction W with
  | nil _ => exact hx
  | @cons x z y e he T ih =>
    exact ih (hclosed hx ⟨e, he⟩ (hW z (List.mem_cons_of_mem _ T.start_mem_support)))
      (fun a ha => hW a (List.mem_cons_of_mem _ ha))

/-- The two extremal rules of the proper-rerouting argument force every
off-frame vertex to have attachments in two distinct frame classes. -/
theorem stable_of_no_straddling_and_no_chords {S : Society V E}
    {R : OrderedLinkage S.G A B n} (hc : S.IsKConnected 3) (hbar : S.Ω.bar ⊆ A ∪ B)
    (hinj : Function.Injective fun p : (i : Fin n) × Fin (R.length i + 1) => R.vertex p.1 p.2)
    (hstraddle : ∀ x, x ∉ R.StableOutside → ∀ i (p r q : Fin (R.length i + 1)),
      p < r → r < q → R.Attaches x (R.vertex i p) → R.Attaches x (R.vertex i q) →
      ¬ R.IsStableAttachment (R.vertex i r))
    (hchord : ∀ i (p q : Fin (R.length i + 1)), S.G.Adj (R.vertex i p) (R.vertex i q) →
      p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1) :
    V(S.G) \ R.frame ⊆ R.StableOutside := by
  classical
  intro x hx
  by_contra hxn
  obtain ⟨a, b, hab, ha, hb⟩ := two_attachments hc hbar hx.2 hx.1
  obtain ⟨i, ⟨a', ha'⟩, _⟩ : ∃ i, a ∈ range (R.vertex i) ∧ b ∈ range (R.vertex i) := by
    have hs : R.SameClass a b := by
      by_contra hs
      exact hxn ⟨a, b, ha, hb, hs⟩
    exact hs.resolve_left hab
  have ha'' : R.Attaches x (R.vertex i a') := ha' ▸ ha
  let I := Finset.univ.filter (fun p : Fin (R.length i + 1) => R.Attaches x (R.vertex i p))
  have hI : I.Nonempty := ⟨a', by simp [I, ha'']⟩
  let p := I.min' hI
  let q := I.max' hI
  have hp : R.Attaches x (R.vertex i p) := by simpa [p, I] using Finset.min'_mem I hI
  have hq : R.Attaches x (R.vertex i q) := by simpa [q, I] using Finset.max'_mem I hI
  have bounds (s : Fin (R.length i + 1)) (hs : R.Attaches x (R.vertex i s)) :
      p ≤ s ∧ s ≤ q := by
    have hm : s ∈ I := by simpa [I] using hs
    exact ⟨Finset.min'_le I s hm, Finset.le_max' I s hm⟩
  have hpq : p < q := by
    refine lt_of_le_of_ne (Finset.min'_le_max' I hI) fun heq => ?_
    obtain ⟨b', hb'⟩ := all_attachments_on_spoke hinj hxn ha'' hb
    have hb'' : R.Attaches x (R.vertex i b') := hb' ▸ hb
    have ea := le_antisymm (heq.symm ▸ (bounds a' ha'').2) (bounds a' ha'').1
    have eb := le_antisymm (heq.symm ▸ (bounds b' hb'').2) (bounds b' hb'').1
    exact hab (ha'.symm.trans (congrArg (R.vertex i) (ea.trans eb.symm)) |>.trans hb')
  let mark (s : Fin (R.length i + 1)) : Prop :=
    s = 0 ∨ s = Fin.last _ ∨ R.IsStableAttachment (R.vertex i s)
  obtain ⟨l, u, hl, hu, hlp, hqu, hgap⟩ :=
    mem_closed_gap mark (p := p) (q := q) (Or.inl rfl) (Or.inr (Or.inl rfl))
      (by
        intro r hpr hrq hm
        rcases hm with he | he | hs
        · exact (not_lt_of_ge (Fin.zero_le p)) (he ▸ hpr)
        · exact (not_lt_of_ge (Fin.le_last q)) (he ▸ hrq)
        · exact hstraddle x hxn i p r q hpr hrq hp hq hs)
  let J : Set V := {R.vertex i l, R.vertex i u}
  let X : Set V := {v |
    (∃ r, l < r ∧ r < u ∧ R.vertex i r = v) ∨
      (v ∉ R.frame ∧ ∀ a, R.Attaches v a → ∃ r, l ≤ r ∧ r ≤ u ∧ R.vertex i r = a)}
  have hj : J ⊆ V(S.G) := by
    intro v hv
    rcases (show v = R.vertex i l ∨ v = R.vertex i u from hv) with rfl | rfl
    · exact R.mem_graph i l
    · exact R.mem_graph i u
  have hn : J.ncard ≤ 2 := by
    dsimp [J]
    have hlu : l < u := hlp.trans_lt (hpq.trans_le hqu)
    have hne : R.vertex i l ≠ R.vertex i u := fun he =>
      hlu.ne (eq_of_heq (Sigma.mk.inj_iff.mp
        (hinj (a₁ := ⟨i, l⟩) (a₂ := ⟨i, u⟩) he)).2)
    exact (ncard_pair hne).le
  have hJframe : J ⊆ R.frame := by
    intro v hv
    rcases (show v = R.vertex i l ∨ v = R.vertex i u from hv) with rfl | rfl
    · exact ordered_mem_frame
    · exact ordered_mem_frame
  have hxX : x ∈ X := Or.inr ⟨hx.2, fun a ha => by
    obtain ⟨r, hr⟩ := all_attachments_on_spoke hinj hxn hp ha
    obtain ⟨hpr, hrq⟩ := bounds r (hr ▸ ha)
    exact ⟨r, hlp.trans hpr, hrq.trans hqu, hr⟩⟩
  have strictly_inside {s : Fin (R.length i + 1)} (hsl : l ≤ s) (hsu : s ≤ u)
      (hsJ : R.vertex i s ∉ J) : l < s ∧ s < u := by
    refine ⟨hsl.lt_of_ne ?_, hsu.lt_of_ne ?_⟩
    · rintro rfl
      exact hsJ (Or.inl rfl)
    · rintro rfl
      exact hsJ (Or.inr rfl)
  have hclosed {v w : V} (hv : v ∈ X) (hw : S.G.Adj v w) (hwJ : w ∉ J) : w ∈ X := by
    rcases hv with ⟨r, hlr, hru, rfl⟩ | ⟨hvF, hvA⟩
    · have hrF : R.vertex i r ∈ R.frame := ordered_mem_frame
      have hr : ¬ R.IsStableAttachment (R.vertex i r) := fun hs => hgap r hlr hru (Or.inr (Or.inr hs))
      by_cases hwF : w ∈ R.frame
      · have hs : R.SameClass (R.vertex i r) w := by
          by_contra hs
          exact hr ⟨hrF, w, hwF, hs, Or.inl hw⟩
        obtain ⟨s, rfl⟩ := class_of_spoke hinj hs
        obtain ⟨h₁, h₂⟩ := hchord i r s hw
        obtain ⟨hs₁, hs₂⟩ := strictly_inside (s := s) (by omega) (by omega) hwJ
        exact Or.inl ⟨s, hs₁, hs₂, rfl⟩
      · have hwA : R.Attaches w (R.vertex i r) := Attaches.of_adj hwF hrF hw.symm
        have hwn : w ∉ R.StableOutside := fun hs => hr (stable_attachment_of_stable hinj hs hwA)
        refine Or.inr ⟨hwF, fun a ha => ?_⟩
        obtain ⟨s, rfl⟩ := all_attachments_on_spoke hinj hwn hwA ha
        refine ⟨s, ?_, ?_, rfl⟩
        · by_contra! hsl
          rcases hl with he | he | hs
          · exact (not_lt_of_ge (Fin.zero_le s)) (he ▸ hsl)
          · exact (not_lt_of_ge (Fin.le_last r)) (he ▸ hlr)
          · exact hstraddle w hwn i s l r hsl hlr ha hwA hs
        · by_contra! hus
          rcases hu with he | he | hs
          · exact (not_lt_of_ge (Fin.zero_le r)) (he ▸ hru)
          · exact (not_lt_of_ge (Fin.le_last s)) (he ▸ hus)
          · exact hstraddle w hwn i r u s hru hus hwA ha hs
    · by_cases hwF : w ∈ R.frame
      · obtain ⟨s, hsl, hsu, rfl⟩ := hvA w (Attaches.of_adj hvF hwF hw)
        exact Or.inl ⟨s, (strictly_inside hsl hsu hwJ).1, (strictly_inside hsl hsu hwJ).2, rfl⟩
      · exact Or.inr ⟨hwF, fun a ha => hvA a (ha.prepend_adj hvF hw)⟩
  obtain ⟨y, hy, W, hW⟩ := exists_walk_to_boundary hc hj (by omega) hx.1 (fun h => hx.2 (hJframe h))
  rcases walk_closed (fun _ _ => hclosed) W hxX hW with ⟨r, hlr, hru, rfl⟩ | ⟨hyF, _⟩
  · rcases hbar hy with hA | hB
    · exact (not_lt_of_ge (Fin.zero_le l)) ((R.mem_source i r).mp hA ▸ hlr)
    · exact (not_lt_of_ge (Fin.le_last u)) ((R.mem_target i r).mp hB ▸ hru)
  · exact hyF (Or.inl (hbar hy))

/-- Every interior vertex of a proper replacement has attachments only
on the spoke being rerouted. -/
def ProperReplacement (R : OrderedLinkage G A B n) (i : Fin n) (Q : Graph V E) : Prop :=
  ∀ z ∈ V(Q), z ∉ R.frame → ∀ a, R.Attaches z a → a ∈ range (R.vertex i)

private theorem ProperReplacement.unstable {i : Fin n} {Q : Graph V E}
    (h : R.ProperReplacement i Q) : ∀ z ∈ V(Q), z ∉ R.StableOutside := by
  intro z hz hs
  obtain ⟨a, b, ha, hb, hn⟩ := hs
  exact hn (Or.inr ⟨i, h z hz ha.offFrame a ha, h z hz hb.offFrame b hb⟩)

private theorem attachment_at_walk_start {x y z a : V} (W : GraphWalk G x y)
    (hW : ∀ w ∈ W.support, w ∉ R.frame) (hz : z ∈ W.support)
    (ha : R.Attaches z a) : R.Attaches x a := by
  obtain ⟨L, U, he⟩ := W.exists_append_of_mem hz
  refine ha.prepend L (fun w hw => hW w ?_)
  rw [he, GraphWalk.mem_support_append]
  exact Or.inl hw

/-- Two attachments of an off-frame component can be joined through
that component, and every interior vertex has the same attachments. -/
theorem exists_attachment_path {x p q : V} (hp : R.Attaches x p) (hq : R.Attaches x q) :
    ∃ Q : Graph V E, IsGraphPathWithEnds G Q p q ∧
      (∀ z ∈ V(Q), z ≠ p → z ≠ q → z ∉ R.frame) ∧
      ∀ z ∈ V(Q), z ∉ R.frame → ∀ a, R.Attaches z a → R.Attaches x a := by
  obtain ⟨hpF, u, W, hW, e, he⟩ := hp
  obtain ⟨hqF, v, T, hT, f, hf⟩ := hq
  let L : GraphWalk G p x := .cons he.symm W.reverse
  let K : GraphWalk G v q := .cons hf (.nil hf.right_mem)
  let U : GraphWalk G x q := T.append K
  obtain ⟨Q, hQ, hQV, _⟩ := exists_isGraphPathWithEnds_of_walk (L.append U)
  have hpieces {z : V} (hz : z ∈ V(Q)) :
      z = p ∨ z = q ∨ z ∈ W.support ∨ z ∈ T.support := by
    rcases (GraphWalk.mem_support_append L U).mp (hQV hz) with hz' | hz'
    · change z ∈ p :: W.reverse.support at hz'
      rcases List.mem_cons.mp hz' with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (by
          simpa only [GraphWalk.support_reverse, List.mem_reverse] using h)))
    · rcases (GraphWalk.mem_support_append T K).mp hz' with h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · change z ∈ [v, q] at h
        rcases (by simpa only [List.mem_cons, List.mem_nil_iff, or_false] using h :
          z = v ∨ z = q) with rfl | h
        · exact Or.inr (Or.inr (Or.inr T.end_mem_support))
        · exact Or.inr (Or.inl h)
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro z hz hpz hqz
    rcases hpieces hz with h | h | h | h
    · exact (hpz h).elim
    · exact (hqz h).elim
    · exact hW z h
    · exact hT z h
  · intro z hz hzF a ha
    rcases hpieces hz with rfl | rfl | h | h
    · exact (hzF hpF).elim
    · exact (hzF hqF).elim
    · exact attachment_at_walk_start W hW h ha
    · exact attachment_at_walk_start T hT h ha

private theorem exists_proper_replacement {x : V} {i : Fin n} {p q : Fin (R.length i + 1)}
    (hinj : Function.Injective fun r : (j : Fin n) × Fin (R.length j + 1) => R.vertex r.1 r.2)
    (hx : x ∉ R.StableOutside)
    (hp : R.Attaches x (R.vertex i p)) (hq : R.Attaches x (R.vertex i q)) :
    ∃ Q : Graph V E, IsGraphPathWithEnds G Q (R.vertex i p) (R.vertex i q) ∧
      (∀ z ∈ V(Q), z ≠ R.vertex i p → z ≠ R.vertex i q → z ∉ R.frame) ∧
      R.ProperReplacement i Q := by
  obtain ⟨Q, hQ, hclean, hA⟩ := exists_attachment_path hp hq
  exact ⟨Q, hQ, hclean, fun z hz hzF _ ha => all_attachments_on_spoke hinj hx hp (hA z hz hzF _ ha)⟩

private theorem proper_replacement_avoids {D : Set V} {i : Fin n}
    {p q : Fin (R.length i + 1)} {Q : Graph V E}
    (hproper : R.ProperReplacement i Q)
    (hclean : ∀ z ∈ V(Q), z ≠ R.vertex i p → z ≠ R.vertex i q → z ∉ R.frame)
    (havoid : ∀ k j, R.vertex k j ∉ D)
    (hD : ∀ z ∈ D, ∃ a ∈ A ∪ B, ∃ W : GraphWalk G z a, ∀ w ∈ W.support, w ∈ D) :
    Disjoint V(Q) D := by
  refine disjoint_left.mpr fun z hz hzD => ?_
  have hn : z ∉ R.frame := hclean z hz
    (fun he => havoid i p (he ▸ hzD)) (fun he => havoid i q (he ▸ hzD))
  obtain ⟨a, ha, W, hW⟩ := hD z hzD
  obtain ⟨b, hb, hbW⟩ := attaches_of_walk_to_frame hn (Or.inl ha) W
  obtain ⟨r, rfl⟩ := hproper z hz hn b hb
  exact havoid i r (hW _ hbW)

/-- A rerouting keeps the same indexed terminal pairs, disjoint simple
spokes and the same avoided vertex set. -/
def IsAdmissibleRerouting (R R' : OrderedLinkage G A B n) (D : Set V) : Prop :=
  (∀ i, R'.vertex i 0 = R.vertex i 0 ∧
    R'.vertex i (Fin.last (R'.length i)) = R.vertex i (Fin.last (R.length i))) ∧
  (∀ i, ∃ W : GraphWalk G (R'.vertex i 0) (R'.vertex i (Fin.last (R'.length i))),
    W.IsSimple ∧ W.support = List.ofFn (R'.vertex i)) ∧
  Function.Injective (fun r : (i : Fin n) × Fin (R'.length i + 1) => R'.vertex r.1 r.2) ∧
  ∀ i j, R'.vertex i j ∉ D

/-- A proper rerouting replaces an interval of one spoke by a path
through a bridge whose attachments all lie on that spoke. -/
def IsProperRerouting (R R' : OrderedLinkage G A B n) : Prop :=
  ∃ (i : Fin n) (p q : Fin (R.length i + 1)) (Q : Graph V E) (mid : List V),
    p.val + 1 < q.val ∧ IsGraphPathWithEnds G Q (R.vertex i p) (R.vertex i q) ∧
    (∀ z ∈ V(Q), z ≠ R.vertex i p → z ≠ R.vertex i q → z ∉ R.frame) ∧
    R.ProperReplacement i Q ∧
    List.ofFn (R'.vertex i) = (List.ofFn (R.vertex i)).take p.val ++
      mid ++ (List.ofFn (R.vertex i)).drop q.val ∧
    (∀ k, k ≠ i → List.ofFn (R'.vertex k) = List.ofFn (R.vertex k)) ∧
    (∀ z ∈ mid, z ∈ V(Q))

/-- A proper rerouting preserves avoidance of a set on each spoke
that initially avoids it, even if other spokes meet that set. -/
theorem disjoint_spoke_of_proper_reroutings
    (hR : Relation.ReflTransGen IsProperRerouting R R')
    {D : Set V} (hD : ∀ z ∈ D, ∃ a ∈ A ∪ B,
      ∃ W : GraphWalk G z a, ∀ w ∈ W.support, w ∈ D)
    (i : Fin n) (hi : Disjoint (range (R.vertex i)) D) :
    Disjoint (range (R'.vertex i)) D := by
  induction hR with
  | refl => exact hi
  | @tail S T _ hST ih =>
    obtain ⟨j, p, q, Q, mid, _, _, hQ, hproper, hmid, hsame, hverts⟩ := hST
    apply disjoint_left.mpr
    rintro x ⟨r, rfl⟩ hx
    have hold {z : V} (hz : z ∈ List.ofFn (S.vertex i)) (h : z ∈ D) : False :=
      disjoint_left.mp ih (List.mem_ofFn.mp hz) h
    have hm : T.vertex i r ∈ List.ofFn (T.vertex i) := List.mem_ofFn.mpr (mem_range_self r)
    by_cases hij : i = j
    · subst j
      rw [hmid] at hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hold (List.take_subset _ _ hm) hx
        · have hxF := hQ _ (hverts _ hm)
            (fun h => disjoint_left.mp ih (mem_range_self p) (h ▸ hx))
            (fun h => disjoint_left.mp ih (mem_range_self q) (h ▸ hx))
          obtain ⟨a, ha, W, hW⟩ := hD _ hx
          obtain ⟨b, hb, hbW⟩ := attaches_of_walk_to_frame hxF (Or.inl ha) W
          exact disjoint_left.mp ih (hproper _ (hverts _ hm) hxF b hb) (hW _ hbW)
      · exact hold (List.drop_subset _ _ hm) hx
    · exact hold (hsame i hij ▸ hm) hx

private theorem proper_reroute {R₀ : OrderedLinkage G A B n} {D : Set V}
    (hR : R₀.IsAdmissibleRerouting R D)
    (hD : ∀ z ∈ D, ∃ a ∈ A ∪ B, ∃ W : GraphWalk G z a, ∀ w ∈ W.support, w ∈ D)
    {i : Fin n} {p q : Fin (R.length i + 1)} {Q : Graph V E} (hpq : p < q)
    (hQ : IsGraphPathWithEnds G Q (R.vertex i p) (R.vertex i q))
    (hclean : ∀ z ∈ V(Q), z ≠ R.vertex i p → z ≠ R.vertex i q → z ∉ R.frame)
    (hproper : R.ProperReplacement i Q) :
    ∃ (R' : OrderedLinkage G A B n) (mid : List V),
      R₀.IsAdmissibleRerouting R' D ∧
      List.ofFn (R'.vertex i) = (List.ofFn (R.vertex i)).take p.val ++
        mid ++ (List.ofFn (R.vertex i)).drop q.val ∧
      (∀ k, k ≠ i → List.ofFn (R'.vertex k) = List.ofFn (R.vertex k)) ∧
      (∀ z ∈ mid, z ∈ V(Q)) ∧
      R.StableOutside ⊆ R'.StableOutside ∧
      ∀ r, p < r → r < q → R.IsStableAttachment (R.vertex i r) → R.vertex i r ∈ R'.StableOutside := by
  obtain ⟨hends, hwalk, hinj, havoid⟩ := hR
  choose W _ hW using hwalk
  have hdis := proper_replacement_avoids hproper hclean havoid hD
  obtain ⟨R', mid, horder, hother, hmid, _, hends', hwalk', hinj', hmono, hgain⟩ :=
    reroute_keeping_stable W hW hinj hpq hQ hclean hproper.unstable
  refine ⟨R', mid, ⟨fun j => ⟨(hends' j).1.trans (hends j).1, (hends' j).2.trans (hends j).2⟩,
    hwalk', hinj', ?_⟩, horder, hother, hmid, hmono, hgain⟩
  intro j r hr
  have hm : R'.vertex j r ∈ List.ofFn (R'.vertex j) := List.mem_ofFn.mpr (mem_range_self r)
  by_cases hji : j = i
  · subst j
    rw [horder] at hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨s, hs⟩ := List.mem_ofFn.mp (List.take_subset _ _ hm)
        exact havoid i s (hs ▸ hr)
      · exact (disjoint_left.mp hdis) (hmid _ hm) hr
    · obtain ⟨s, hs⟩ := List.mem_ofFn.mp (List.drop_subset _ _ hm)
      exact havoid i s (hs ▸ hr)
  · rw [hother j hji] at hm
    obtain ⟨s, hs⟩ := List.mem_ofFn.mp hm
    exact havoid j s (hs ▸ hr)

private theorem stableOutside_subset_graph : R.StableOutside ⊆ V(G) := by
  intro x hx
  obtain ⟨_, _, ha, _, _⟩ := hx
  exact ha.mem_graph

private theorem stableOutside_finite (hg : V(G).Finite) : R.StableOutside.Finite :=
  hg.subset stableOutside_subset_graph

private theorem shorter_of_reroute_by_edge {i : Fin n} {p q : Fin (R.length i + 1)}
    (hpq : p.val + 1 < q.val) {mid : List V}
    (hinj : Function.Injective fun r : (k : Fin n) × Fin (R'.length k + 1) => R'.vertex r.1 r.2)
    (horder : List.ofFn (R'.vertex i) = (List.ofFn (R.vertex i)).take p.val ++
      mid ++ (List.ofFn (R.vertex i)).drop q.val)
    (hother : ∀ k, k ≠ i → List.ofFn (R'.vertex k) = List.ofFn (R.vertex k))
    (hmid : ∀ z ∈ mid, z = R.vertex i p ∨ z = R.vertex i q) :
    (∑ k, R'.length k) < ∑ k, R.length k := by
  have hnodup : (List.ofFn (R'.vertex i)).Nodup :=
    List.nodup_ofFn.mpr fun p q he =>
      eq_of_heq (Sigma.mk.inj_iff.mp (hinj (a₁ := ⟨i, p⟩) (a₂ := ⟨i, q⟩) he)).2
  rw [horder] at hnodup
  have htail : R.vertex i q ∈ (List.ofFn (R.vertex i)).drop q.val := by
    refine List.mem_drop_iff_getElem.mpr ⟨0, ?_, ?_⟩
    · simpa only [List.length_ofFn, Nat.zero_add] using q.isLt
    · simp only [Nat.add_zero, List.getElem_ofFn]
  have hmid' : ∀ z ∈ mid, z = R.vertex i p := by
    intro z hz
    refine (hmid z hz).resolve_right fun h => ?_
    exact (List.disjoint_left.mp hnodup.disjoint) (List.mem_append_right _ hz) (h.symm ▸ htail)
  have hnodupmid := (List.nodup_append'.mp (List.nodup_append'.mp hnodup).1).2.1
  have hlen : mid.length ≤ 1 := by
    cases mid with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest =>
        have ha := hmid' a (by simp)
        have hb := hmid' b (by simp)
        exact ((List.nodup_cons.mp hnodupmid).1 (by simp [ha, hb])).elim
  have hlen' := congrArg List.length horder
  rw [List.length_ofFn, List.length_append, List.length_append, List.length_take,
    List.length_drop, List.length_ofFn] at hlen'
  have hlt : R'.length i < R.length i := by
    have hp := p.isLt
    have hq := q.isLt
    omega
  have heq (k : Fin n) (hk : k ≠ i) : R'.length k = R.length k := by
    have he := congrArg List.length (hother k hk)
    simpa only [List.length_ofFn, Nat.add_right_cancel_iff] using he
  exact Finset.sum_lt_sum (fun k _ => by
    rcases eq_or_ne k i with rfl | h
    · exact hlt.le
    · exact (heq k h).le) ⟨i, Finset.mem_univ i, hlt⟩

/-- In a 3-connected society the ordinary transaction can be rerouted
with stable off-frame components and no same-spoke chords. A protected
set can be avoided if each of its vertices reaches a boundary terminal
within the protected set. This is the disjoint-spoke case of KNTW
Lemma 4.7. -/
theorem exists_stable_rerouting {S : Society V E} {R₀ : OrderedLinkage S.G A B n}
    (hc : S.IsKConnected 3) (hbar : S.Ω.bar ⊆ A ∪ B)
    {D : Set V} (h₀ : R₀.IsAdmissibleRerouting R₀ D)
    (hD : ∀ z ∈ D, ∃ a ∈ A ∪ B, ∃ W : GraphWalk S.G z a, ∀ w ∈ W.support, w ∈ D) :
    ∃ R : OrderedLinkage S.G A B n, R₀.IsAdmissibleRerouting R D ∧
      Relation.ReflTransGen IsProperRerouting R₀ R ∧
      V(S.G) \ R.frame ⊆ R.StableOutside ∧
      ∀ i (p q : Fin (R.length i + 1)), S.G.Adj (R.vertex i p) (R.vertex i q) →
        p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 := by
  classical
  let loss (R : OrderedLinkage S.G A B n) :=
    V(S.G).ncard - R.StableOutside.ncard
  let span (R : OrderedLinkage S.G A B n) := ∑ i, R.length i
  let feasible (R : OrderedLinkage S.G A B n) :=
    R₀.IsAdmissibleRerouting R D ∧ Relation.ReflTransGen IsProperRerouting R₀ R
  let P (d : ℕ) := ∃ R, feasible R ∧ loss R = d
  have hP : ∃ d, P d := ⟨loss R₀, R₀, ⟨h₀, .refl⟩, rfl⟩
  let d := Nat.find hP
  let Q (m : ℕ) := ∃ R, feasible R ∧ loss R = d ∧ span R = m
  have hQ : ∃ m, Q m := by
    obtain ⟨R, hR, hRloss⟩ := Nat.find_spec hP
    exact ⟨span R, R, hR, hRloss, rfl⟩
  obtain ⟨R, ⟨hR, hseq⟩, hRd, hRm⟩ := Nat.find_spec hQ
  have score_bound (R' : OrderedLinkage S.G A B n) :
      R'.StableOutside.ncard ≤ V(S.G).ncard := ncard_le_ncard stableOutside_subset_graph S.finite_V
  have hbest (R' : OrderedLinkage S.G A B n) (hR' : feasible R') :
      R'.StableOutside.ncard ≤ R.StableOutside.ncard := by
    have hd := Nat.find_min' hP (show P (loss R') from ⟨R', hR', rfl⟩)
    change d ≤ loss R' at hd
    have hs := score_bound R'
    have ht := score_bound R
    dsimp [loss] at hd hRd
    omega
  have hshortest (R' : OrderedLinkage S.G A B n) (hR' : feasible R')
      (hmono : R.StableOutside ⊆ R'.StableOutside) : span R ≤ span R' := by
    have hcard := le_antisymm (hbest R' hR')
      (ncard_le_ncard hmono (stableOutside_finite S.finite_V))
    have hd : loss R' = d := by simpa only [loss, hcard] using hRd
    have hm := Nat.find_min' hQ (show Q (span R') from ⟨R', hR', hd, rfl⟩)
    exact hRm ▸ hm
  have hstraddle : ∀ x, x ∉ R.StableOutside → ∀ i (p r q : Fin (R.length i + 1)),
      p < r → r < q → R.Attaches x (R.vertex i p) → R.Attaches x (R.vertex i q) →
      ¬ R.IsStableAttachment (R.vertex i r) := by
    intro x hx i p r q hpr hrq hp hq hr
    obtain ⟨Q, hQ, hclean, hproper⟩ := exists_proper_replacement hR.2.2.1 hx hp hq
    obtain ⟨R', mid, hR', horder, hother, hmid, hmono, hgain⟩ :=
      proper_reroute hR hD (hpr.trans hrq) hQ hclean hproper
    have hseq' : Relation.ReflTransGen IsProperRerouting R₀ R' := hseq.tail
      ⟨i, p, q, Q, mid, by omega, hQ, hclean, hproper, horder, hother, hmid⟩
    have hstrict : R.StableOutside ⊂ R'.StableOutside := (ssubset_iff_of_subset hmono).mpr
      ⟨R.vertex i r, hgain r hpr hrq hr, fun h => stable_offFrame h ordered_mem_frame⟩
    exact (not_lt_of_ge (hbest R' ⟨hR', hseq'⟩))
      (ncard_lt_ncard hstrict (stableOutside_finite S.finite_V))
  have hnoLongChord (i : Fin n) (p q : Fin (R.length i + 1))
      (hadj : S.G.Adj (R.vertex i p) (R.vertex i q)) : q.val ≤ p.val + 1 := by
    by_contra! hlo
    obtain ⟨e, he⟩ := hadj
    let W : GraphWalk S.G (R.vertex i p) (R.vertex i q) := .cons he (.nil he.right_mem)
    obtain ⟨Q, hQ, hQV, _⟩ := exists_isGraphPathWithEnds_of_walk W
    have htwo (z : V) (hz : z ∈ V(Q)) : z = R.vertex i p ∨ z = R.vertex i q := by
      simpa only [W, mem_ofPred_eq, GraphWalk.support_cons, GraphWalk.support_nil,
        List.mem_cons, List.mem_nil_iff, or_false] using hQV hz
    have hclean (z : V) (hz : z ∈ V(Q)) (hp : z ≠ R.vertex i p) (hq : z ≠ R.vertex i q) :
        z ∉ R.frame := ((htwo z hz).elim hp hq).elim
    have hproper : R.ProperReplacement i Q := by
      intro z hz hzF
      rcases htwo z hz with rfl | rfl
      · exact (hzF ordered_mem_frame).elim
      · exact (hzF ordered_mem_frame).elim
    have hpq : p < q := by exact Nat.lt_of_succ_lt hlo
    obtain ⟨R', mid, hR', horder, hother, hmid, hmono, _⟩ :=
      proper_reroute hR hD hpq hQ hclean hproper
    have hseq' : Relation.ReflTransGen IsProperRerouting R₀ R' := hseq.tail
      ⟨i, p, q, Q, mid, hlo, hQ, hclean, hproper, horder, hother, hmid⟩
    have hl := shorter_of_reroute_by_edge hlo hR'.2.2.1 horder hother (fun z hz => htwo z (hmid z hz))
    exact (not_lt_of_ge (hshortest R' ⟨hR', hseq'⟩ hmono)) hl
  have hchord (i : Fin n) (p q : Fin (R.length i + 1))
      (h : S.G.Adj (R.vertex i p) (R.vertex i q)) : p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1 :=
    ⟨hnoLongChord i q p h.symm, hnoLongChord i p q h⟩
  exact ⟨R, hR, hseq, stable_of_no_straddling_and_no_chords hc hbar hR.2.2.1 hstraddle hchord, hchord⟩

private theorem edge_between_consecutive_support {x y : V} (W : GraphWalk G x y)
    (k : ℕ) (hk : k + 1 < W.support.length) :
    ∃ e ∈ W.edges, G.IsLink e (W.support[k]'(by omega)) W.support[k + 1] := by
  induction W generalizing k with
  | nil _ =>
    rw [GraphWalk.support_nil, List.length_singleton] at hk
    omega
  | @cons x z y e he T ih =>
    cases k with
    | zero =>
      refine ⟨e, List.mem_cons_self, ?_⟩
      cases T <;> exact he
    | succ k =>
      have ht : k + 1 < T.support.length := by
        simp only [GraphWalk.support_cons, List.length_cons] at hk
        omega
      obtain ⟨f, hf, hlink⟩ := ih k ht
      exact ⟨f, List.mem_cons_of_mem _ hf, hlink⟩

/-- In a simple graph without long chords, an edge whose ends lie in
one frame class is already an edge of a spoke. -/
theorem edge_of_sameClass_mem_spoke (hG : G.Simple)
    (W : ∀ i, GraphWalk G (R.vertex i 0) (R.vertex i (Fin.last (R.length i))))
    (hW : ∀ i, (W i).support = List.ofFn (R.vertex i))
    (hchord : ∀ i (p q : Fin (R.length i + 1)), G.Adj (R.vertex i p) (R.vertex i q) →
      p.val ≤ q.val + 1 ∧ q.val ≤ p.val + 1)
    {e : E} {x y : V} (he : G.IsLink e x y) (hxy : R.SameClass x y) :
    ∃ i, e ∈ (W i).edges := by
  let _ : G.Simple := hG
  rcases hxy with rfl | ⟨i, ⟨p, rfl⟩, ⟨q, rfl⟩⟩
  · exact (he.ne rfl).elim
  refine ⟨i, ?_⟩
  have hne : p.val ≠ q.val := fun h => he.ne (congrArg (R.vertex i) (Fin.ext h))
  obtain ⟨hpq, hqp⟩ := hchord i p q he.adj
  have edge_mem (r s : Fin (R.length i + 1)) (hrs : r.val + 1 = s.val)
      (hr : G.IsLink e (R.vertex i r) (R.vertex i s)) : e ∈ (W i).edges := by
    have hs : r.val + 1 < (W i).support.length := by rw [hW, List.length_ofFn, hrs]; exact s.isLt
    obtain ⟨f, hf, hf'⟩ := edge_between_consecutive_support (W i) r.val hs
    have hlink : G.IsLink f (R.vertex i r) (R.vertex i s) := by
      simpa only [hW, hrs, List.getElem_ofFn] using hf'
    exact (hG.eq_of_isLink hr hlink).symm ▸ hf
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact edge_mem p q (by omega) he
  · exact edge_mem q p (by omega) he.symm

end Paper2.ExtKNTW18Leaps.OrderedLinkage
