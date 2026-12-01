import C21.HelperContractionBlocker
import C21.HelperIsolator

/-! Rerooting the density-one blocker of two adjacent degree-five nonroots. -/

namespace C21.Graph.RootedSeparation

open Finset

variable {G : Graph}

private def twoRootTarget (t : Fin 5 ↪ Fin G.n) (i j : Fin 5) : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ ¬G.graph.Adj (t a) (t b) ∧ (a=i ∨ b=i ∨ a=j ∨ b=j)
  symm := by
    rintro a b ⟨ne,no,h⟩
    exact ⟨ne.symm,fun e => no e.symm,by tauto⟩
  loopless := by intro a h; exact h.1 rfl

private theorem allowed_of_edge_count {H : SimpleGraph (Fin 5)} {d : ℤ}
    (le : (edgeCount H : ℤ) ≤ d) : Allowed d H := by
  unfold Allowed
  omega

private theorem meets {T : Finset (Fin G.n)} {a b : Fin G.n} :
    s(a,b) ∈ incidentEdges G.graph T ↔ G.graph.Adj a b ∧ (a ∈ T ∨ b ∈ T) := by
  rw [mem_incidentEdges]
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨e,w,hw,rfl|rfl⟩
    · exact ⟨e,.inl hw⟩
    · exact ⟨e,.inr hw⟩
  · rintro ⟨e,h|h⟩
    · exact ⟨e,a,h,.inl rfl⟩
    · exact ⟨e,b,h,.inr rfl⟩

/-- A density-one region with its two private contacts removed has enough
density to supply every missing edge incident to either new root. -/
private theorem rerootDensity (T : Finset (Fin G.n)) (t : Fin 5 ↪ Fin G.n)
    {i j : Fin 5} (ij : i ≠ j) {p q : Fin G.n}
    (ti : t i ∈ T) (tj : t j ∈ T) (dense : density G T = 1)
    (neighbours : ∀ a ∈ T, a = t i ∨ a = t j → ∀ b, G.graph.Adj a b →
      b ∈ T ∨ b ∈ rootSet t ∨ s(a,b) = s(p,t i) ∨ s(a,b) = s(q,t j)) :
    (edgeCount (twoRootTarget t i j) : ℤ) ≤ density G (T \ {t i,t j}) := by
  classical
  let R := T \ {t i,t j}
  let J := twoRootTarget t i j
  let N : Finset (Sym2 (Fin G.n)) := J.edgeFinset.image (Sym2.map t)
  let I := incidentEdges G.graph T
  let L := incidentEdges G.graph R
  let candidate := (((univ.erase i).image (fun a => s(t i,t a))) ∪
    (((univ.erase i).erase j).image (fun a => s(t j,t a))))
  let extra := ({s(p,t i),s(q,t j)} : Finset (Sym2 (Fin G.n)))
  have sizeC : candidate.card ≤ 7 := by
    have h := Finset.card_union_le ((univ.erase i).image (fun a => s(t i,t a)))
      (((univ.erase i).erase j).image (fun a => s(t j,t a)))
    have h₁ := Finset.card_image_le (s := univ.erase i) (f := fun a => s(t i,t a))
    have h₂ := Finset.card_image_le (s := (univ.erase i).erase j) (f := fun a => s(t j,t a))
    have rem₁ := Finset.card_erase_add_one (Finset.mem_univ i)
    have rem₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ j⟩ :
      j ∈ univ.erase i)
    change _ ≤ 7
    change candidate.card ≤ _ at h
    simp only [Finset.card_univ,Fintype.card_fin] at rem₁
    omega
  have sizeE : extra.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have cand {a b : Fin 5} (ab : a ≠ b) (hit : a=i ∨ b=i ∨ a=j ∨ b=j) :
      s(t a,t b) ∈ candidate := by
    have one (w) (ne : w ≠ i) : s(t i,t w) ∈ candidate := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,rfl⟩)
    have two (w) (nw : w ≠ j) : s(t j,t w) ∈ candidate := by
      by_cases e : w = i
      · subst w; rw [Sym2.eq_swap]; exact one j ij.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,Finset.mem_erase.mpr
        ⟨nw,Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩⟩,rfl⟩)
    rcases hit with rfl|rfl|rfl|rfl
    · exact one _ ab.symm
    · rw [Sym2.eq_swap]; exact one _ ab
    · exact two _ ab.symm
    · rw [Sym2.eq_swap]; exact two _ ab
  have inC {a b : Fin G.n} (ab : a ≠ b) (aHit : a = t i ∨ a = t j)
      (br : b ∈ rootSet t) : s(a,b) ∈ candidate := by
    obtain ⟨k,rfl⟩ := (mem_roots t _).mp br
    rcases aHit with rfl|rfl
    · exact cand (fun e => ab (congrArg t e)) (.inl rfl)
    · exact cand (fun e => ab (congrArg t e)) (.inr (.inr (.inl rfl)))
  have decode {e} (h : e ∈ N) : ∃ a b, J.Adj a b ∧ e = s(t a,t b) := by
    obtain ⟨x,he,rfl⟩ := Finset.mem_image.mp h
    induction x using Sym2.inductionOn with
    | _ a b => exact ⟨a,b,SimpleGraph.mem_edgeFinset.mp he,rfl⟩
  have dis : Disjoint I N := by
    apply Finset.disjoint_left.mpr
    intro x hx hn
    obtain ⟨a,b,edge,rfl⟩ := decode hn
    exact edge.2.1 (meets.mp hx).1
  have represent {a b : Fin G.n} (ha : a ∈ T) (ab : G.graph.Adj a b) :
      s(a,b) ∈ (L ∪ candidate) ∪ extra := by
    by_cases ar : a ∈ R
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (meets.mpr ⟨ab,.inl ar⟩))
    have hit {x : Fin G.n} (xt : x ∈ T) (xr : x ∉ R) : x = t i ∨ x = t j := by
      by_contra no
      exact xr (Finset.mem_sdiff.mpr ⟨xt,by simpa using no⟩)
    have ah := hit ha ar
    have half (br : b ∈ rootSet t) :=
      Finset.mem_union_left extra (Finset.mem_union_right L (inC ab.ne ah br))
    rcases neighbours a ha ah b ab with bt|br|eq|eq
    · by_cases h : b ∈ R
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (meets.mpr ⟨ab,.inr h⟩))
      rcases hit bt h with e|e
      · exact half ((mem_roots t b).mpr ⟨i,e.symm⟩)
      · exact half ((mem_roots t b).mpr ⟨j,e.symm⟩)
    · exact half br
    · exact Finset.mem_union_right _ (Finset.mem_insert.mpr (.inl eq))
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr eq))
  have cover : I ∪ N ⊆ (L ∪ candidate) ∪ extra := by
    intro e he
    rcases Finset.mem_union.mp he with hi|hn
    · induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ab,ha|hb⟩ := meets.mp hi
        · exact represent ha ab
        · rw [Sym2.eq_swap]; exact represent hb ab.symm
    · obtain ⟨a,b,edge,rfl⟩ := decode hn
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (cand edge.1 edge.2.2))
  have total := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint dis] at total
  have upper := Finset.card_union_le (L ∪ candidate) extra
  have mid := Finset.card_union_le L candidate
  have sizeN : N.card = edgeCount J := by
    rw [edgeCount,Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
    exact Finset.card_image_of_injective _ (Sym2.map.injective t.injective)
  have sz := Finset.card_sdiff_add_card_eq_card
    (show ({t i,t j} : Finset _) ⊆ T from Finset.insert_subset ti (Finset.singleton_subset_iff.mpr tj))
  have tw : ({t i,t j} : Finset _).card = 2 := by simp [t.injective.ne ij]
  change R.card + _ = T.card at sz
  change (edgeCount J : ℤ) ≤ (L.card : ℤ) - 4*(R.card : ℤ)
  change (I.card : ℤ) - 4*(T.card : ℤ) = 1 at dense
  omega

/-- Two disjoint connected helpers each meeting every prescribed root bag.
Their mutual edge may be omitted. -/
theorem completeHelperBags (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n))
    (B : Fin 5 ⊕ Fin 2 → Fin G.n → Prop)
    (rooted : ∀ i, B (.inl i) (r i))
    (inhabited : ∀ i : Fin 2, ∃ x, B (.inr i) x)
    (exclusive : ∀ {i j x}, B i x → B j x → i = j)
    (connected : ∀ {i x y}, B i x → B i y → Within G.graph (B i) x y)
    (support : ∀ i x, B i x → x ∈ A ∨ x ∈ rootSet r)
    (contact : ∀ i j, ∃ x y, B (.inl i) x ∧ B (.inr j) y ∧ G.graph.Adj x y) :
    Nonempty (RootedModel (helperGraph 5 6) G r A rootSlot) := by
  let e : Fin 5 ⊕ Fin 2 ≃ Fin 7 := finSumFinEquiv
  have left (i : Fin 5) : e (.inl i) = rootSlot i := rfl
  have noRight : ∀ a b : Fin 2, ¬(helperGraph 5 6).Adj (e (.inr a)) (e (.inr b)) := by
    unfold helperGraph minusPair omitted
    decide
  refine ⟨{ toModel := { bag := fun i => B (e.symm i), inhabited := ?_, exclusive := ?_,
                         connected := connected, contact := ?_ },
            rooted := ?_, support := fun i => support (e.symm i) }⟩
  · intro k
    cases h : e.symm k with
    | inl i => exact ⟨r i,rooted i⟩
    | inr j => exact inhabited j
  · intro a b x ha hb
    exact e.symm.injective (exclusive ha hb)
  · intro k l ed
    obtain ⟨a,rfl⟩ := e.surjective k
    obtain ⟨b,rfl⟩ := e.surjective l
    simp only [Equiv.symm_apply_apply]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have bound := ed.2
        change 5 ≤ i.val ∨ 5 ≤ j.val at bound
        omega
      | inr j => exact contact _ _
    | inr i =>
      cases b with
      | inl j =>
        obtain ⟨x,y,hx,hy,edge⟩ := contact j i
        exact ⟨y,x,hy,hx,edge.symm⟩
      | inr j => exact (noRight _ _ ed).elim
  · intro i; rw [← left,Equiv.symm_apply_apply]; exact rooted _

/-- Attach a fresh vertex to each private-root bag and retain the selected
boundary bags. The other selected boundary vertices touch both fresh vertices. -/
private theorem extendPrivateBags (U R : Finset (Fin G.n)) (sub : R ⊆ U)
    (s t : Fin 5 ↪ Fin G.n) (sout : ∀ a, s a ∉ U) {i j : Fin 5} (ij : i ≠ j)
    (f g : Fin 2 → Fin G.n) (ends : f 0 = t i ∧ f 1 = t j) (gf : ∀ k, G.graph.Adj (g k) (f k))
    (fr : ∀ k, f k ∈ U ∧ f k ∉ R) (gr : ∀ k, g k ∈ U ∧ g k ∉ R ∧ g k ∉ rootSet t)
    (gd : Function.Injective g)
    (outside : ∀ a, s a ∉ rootSet t → ∀ k, G.graph.Adj (s a) (g k))
    (M : RootedModel (twoRootTarget t i j) G t R id) :
    Nonempty (RootedModel (helperGraph 5 6) G s U rootSlot) := by
  classical
  let anchor : Fin 5 ⊕ Fin 2 → Fin G.n := Sum.elim s f
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have fi : Function.Injective f := by
    intro k l eq
    rcases two k with rfl|rfl <;> rcases two l with rfl|rfl
    · rfl
    · exact (ij (t.injective (ends.1.symm.trans (eq.trans ends.2)))).elim
    · exact (ij (t.injective (ends.1.symm.trans (eq.symm.trans ends.2)))).elim
    · rfl
  have ai : Function.Injective anchor := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (s.injective h)
      | inr b => change s a = f b at h; exact (sout a (h ▸ (fr b).1)).elim
    | inr a =>
      cases b with
      | inl b => change f a = s b at h; exact (sout b (h ▸ (fr a).1)).elim
      | inr b => exact congrArg Sum.inr (fi h)
  have ar (a) : anchor a ∉ R := by
    cases a with
    | inl a => exact fun h => sout a (sub h)
    | inr b => exact (fr b).2
  have froot (k) : f k ∈ rootSet t := by
    rcases two k with rfl|rfl
    · exact (mem_roots _ _).mpr ⟨i,ends.1.symm⟩
    · exact (mem_roots _ _).mpr ⟨j,ends.2.symm⟩
  have ag (a k) : anchor a ≠ g k := by
    cases a with
    | inl a => change s a ≠ g k; exact fun e => sout a (e ▸ (gr k).1)
    | inr a => exact fun e => (gr k).2.2 (e ▸ froot a)
  let core (a : Fin 5 ⊕ Fin 2) (x : Fin G.n) :=
    x = anchor a ∨ ∃ h, t h = anchor a ∧ M.bag h x
  have anchored (a) : core a (anchor a) := .inl rfl
  have owns {h x} (mem : M.bag h x) (out : x ∉ R) : x = t h := by
    obtain ⟨l,rfl⟩ := (mem_roots _ _).mp ((M.support h x mem).resolve_left out)
    exact congrArg t (M.exclusive (M.rooted l) mem : l = h)
  have locate {a x} (mem : core a x) (out : x ∉ R) : x = anchor a := by
    rcases mem with e|⟨h,eq,m⟩
    · exact e
    · exact (owns m out).trans eq
  have unique {a b x} (am : core a x) (bm : core b x) : a=b := by
    apply ai
    by_cases h : x ∈ R
    · rcases am with eq|⟨k,e,km⟩
      · exact (ar a (eq ▸ h)).elim
      rcases bm with eq|⟨l,d,lm⟩
      · exact (ar b (eq ▸ h)).elim
      exact e.symm.trans ((congrArg t (M.exclusive km lm)).trans d)
    · exact (locate am h).symm.trans (locate bm h)
  let B (a : Fin 5 ⊕ Fin 2) (x : Fin G.n) := core a x ∨ ∃ k, a = .inr k ∧ x = g k
  have go (a x) (h : B a x) : Within G.graph (B a) (anchor a) x := by
    rcases h with (h|⟨k,e,m⟩)|⟨k,rfl,rfl⟩
    · subst x; exact Within.refl (.inl (anchored a))
    · exact ((M.connected (M.rooted k) m).mono (fun w hw => Or.inl (Or.inr ⟨k,e,hw⟩))) |>
        fun path => e ▸ path
    · exact (Within.refl (.inl (anchored (.inr k)))).step (gf k).symm (.inr ⟨k,rfl,rfl⟩)
  apply completeHelperBags s U B (fun a => .inl (anchored (.inl a))) (fun k => ⟨f k,.inl (anchored (.inr k))⟩)
  · intro a b x ha hb
    rcases ha with h|⟨k,rfl,rfl⟩ <;> rcases hb with h'|⟨l,rfl,e⟩
    · exact unique h h'
    · exact (ag _ l ((locate (e ▸ h) (gr l).2.1).symm)).elim
    · exact (ag _ k ((locate h' (gr k).2.1).symm)).elim
    · exact congrArg Sum.inr (gd e)
  · intro a x y hx hy
    exact (go _ _ hx).reverse.trans (go _ _ hy)
  · intro a x hx
    rcases hx with h|⟨k,rfl,rfl⟩
    · by_cases xr : x ∈ R
      · exact .inl (sub xr)
      rw [locate h xr]
      cases a with
      | inl a => exact .inr ((mem_roots _ _).mpr ⟨a,rfl⟩)
      | inr a => exact .inl (fr a).1
    · exact .inl (gr k).1
  · intro a k
    by_cases rt : s a ∈ rootSet t
    · obtain ⟨h,mh⟩ := (mem_roots _ _).mp rt
      obtain ⟨l,ml,lhit⟩ : ∃ l, t l = f k ∧ (l = i ∨ l = j) := by
        rcases two k with rfl|rfl
        · exact ⟨i,ends.1.symm,.inl rfl⟩
        · exact ⟨j,ends.2.symm,.inr rfl⟩
      by_cases edge : G.graph.Adj (s a) (f k)
      · exact ⟨s a,f k,.inl (anchored (.inl a)),.inl (anchored (.inr k)),edge⟩
      have tgt : (twoRootTarget t i j).Adj h l := by
        refine ⟨fun e => sout a ((mh.symm.trans ((congrArg t e).trans ml)) ▸ (fr k).1),?_,?_⟩
        · simpa only [mh,ml] using edge
        · tauto
      obtain ⟨x,y,hx,hy,e⟩ := M.contact tgt
      exact ⟨x,y,.inl (.inr ⟨h,mh,hx⟩),.inl (.inr ⟨l,ml,hy⟩),e⟩
    · exact ⟨s a,g k,.inl (anchored (.inl a)),.inr ⟨k,rfl,rfl⟩,outside a rt k⟩

/-- Given the five-fragment blocking the contraction of the pair, the rooted
targets theorem on its rerooted interior gives two helpers at every choice
of five vertices of the enlarged boundary. -/
theorem degreeFivePairBoundaryHelpers (targets : RootedTargets) (A T : Finset (Fin G.n))
    (light : Light G A) (ta : T ⊆ A) {p q : Fin G.n} (pq : G.graph.Adj p q)
    (degP : G.deg p = 5) (degQ : G.deg q = 5) (tri : G.trianglesOn p q = 3)
    (order : (G.boundary T).card = 5) (hp : p ∈ G.boundary T) (hq : q ∈ G.boundary T)
    (dense : density G T = 1) (miss : ∀ w ∈ T, G.graph.Adj p w → ¬G.graph.Adj q w) :
    HelperIsolator.BoundaryHelpers G (T ∪ {p,q}) := by
  classical
  let U := T ∪ {p,q}
  let C := univ.filter (fun w => G.graph.Adj p w ∧ G.graph.Adj q w)
  have inC {w} : w ∈ C ↔ G.graph.Adj p w ∧ G.graph.Adj q w := by simp [C]
  have count : C.card = 3 := tri
  have outC {w} (hw : w ∈ T) (wc : w ∈ C) : False :=
    miss w hw (inC.mp wc).1 (inC.mp wc).2
  obtain ⟨pout,u,ut,up⟩ := (mem_vertexBoundary _ _ _).mp hp
  obtain ⟨qout,v,vt,vq⟩ := (mem_vertexBoundary _ _ _).mp hq
  have uv : u ≠ v := fun e => miss u ut up.symm (e ▸ vq.symm)
  have exactN {s z w} (sz : G.graph.Adj s z) (sw : G.graph.Adj s w)
      (degree : G.deg s = 5) (zw : z ≠ w) (wfree : w ∉ C)
      (zfree : z ∉ C) (sees : ∀ x ∈ C, G.graph.Adj s x) :
      ∀ x, G.graph.Adj s x ↔ x=z ∨ x=w ∨ x ∈ C := by
    let H := insert z (insert w C)
    have sub : H ⊆ G.neighbours s := by
      intro x hx
      apply (mem_neighbours _ _ _).mpr
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact sz
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact sw
      · exact sees _ hx
    have size : H.card = 5 := by
      simp [H,Finset.card_insert_of_not_mem,wfree,zw,zfree,count]
    have equal := Finset.eq_of_subset_of_card_le sub (by rw [card_neighbours,degree,size])
    intro x; rw [← mem_neighbours,← equal]; simp [H]
  have nP := exactN pq up.symm degP (fun e => qout (e ▸ ut)) (outC ut)
    (fun h => (inC.mp h).2.ne rfl) (fun _ h => (inC.mp h).1)
  have nQ := exactN pq.symm vq.symm degQ (fun e => pout (e ▸ vt)) (outC vt)
    (fun h => (inC.mp h).1.ne rfl) (fun _ h => (inC.mp h).2)
  have onlyP {x} (xt : x ∈ T) (px : G.graph.Adj p x) : x=u := by
    rcases (nP x).mp px with e|e|hc
    · exact (qout (e ▸ xt)).elim
    · exact e
    · exact (outC xt hc).elim
  have onlyQ {x} (xt : x ∈ T) (qx : G.graph.Adj q x) : x=v := by
    rcases (nQ x).mp qx with e|e|hc
    · exact (pout (e ▸ xt)).elim
    · exact e
    · exact (outC xt hc).elim
  let D := G.boundary T \ {p,q}
  let Z := insert u (insert v D)
  let R := T \ {u,v}
  have dOut {x} (xd : x ∈ D) : x ∉ T := ((mem_vertexBoundary _ _ _).mp
    (Finset.mem_sdiff.mp xd).1).1
  have dSize : D.card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card
      (show ({p,q} : Finset _) ⊆ G.boundary T from Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
    have b : ({p,q} : Finset _).card = 2 := by simp [pq.ne]
    change D.card + _ = _ at h
    omega
  have zu : u ∈ Z := Finset.mem_insert_self _ _
  have zv : v ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have zd {x} (h : x ∈ D) : x ∈ Z := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have zSize : Z.card = 5 := by
    have nu : u ∉ D := fun h => dOut h ut
    have nv : v ∉ D := fun h => dOut h vt
    simp [Z,Finset.card_insert_of_not_mem,nv,nu,uv,dSize]
  let e : Fin 5 ≃ ↥Z := Fintype.equivOfCardEq (by simp [zSize])
  let t : Fin 5 ↪ Fin G.n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have roots : rootSet t = Z := by
    ext w; rw [mem_roots]
    constructor
    · rintro ⟨a,rfl⟩; exact (e a).property
    · intro h; obtain ⟨a,m⟩ := e.surjective ⟨w,h⟩; exact ⟨a,congrArg Subtype.val m⟩
  obtain ⟨i,ti⟩ := (mem_roots t u).mp (roots ▸ zu)
  obtain ⟨j,tj⟩ := (mem_roots t v).mp (roots ▸ zv)
  have distinct : i ≠ j := fun eq => uv (ti.symm.trans ((congrArg t eq).trans tj))
  have inR {x} : x ∈ R ↔ x ∈ T ∧ x ≠ u ∧ x ≠ v := by simp [R,and_assoc]
  have other {x} (xb : x ∈ G.boundary T) (px : x ≠ p) (qx : x ≠ q) : x ∈ D :=
    Finset.mem_sdiff.mpr ⟨xb,by simp [px,qx]⟩
  have sideR : Side G t R := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro w hw root
      obtain ⟨ht,nu,nv⟩ := inR.mp hw
      simp only [roots,Z,Finset.mem_insert] at root
      rcases root with hu|hv|hd
      · exact nu hu
      · exact nv hv
      · exact dOut hd ht
    · intro x hx
      obtain ⟨out,w,wr,wx⟩ := (mem_vertexBoundary _ _ _).mp hx
      obtain ⟨wt,wu,wv⟩ := inR.mp wr
      rw [roots]
      by_cases xt : x ∈ T
      · rcases eq_or_ne x u with rfl|ne
        · exact zu
        rcases eq_or_ne x v with rfl|ne'
        · exact zv
        exact (out (inR.mpr ⟨xt,ne,ne'⟩)).elim
      · have xb := (mem_vertexBoundary _ _ _).mpr ⟨xt,w,wt,wx⟩
        exact zd (other xb (fun e => wu (onlyP wt (e ▸ wx.symm)))
          (fun e => wv (onlyQ wt (e ▸ wx.symm))))
  have countR : (edgeCount (twoRootTarget t i j) : ℤ) ≤ density G R := by
    have aux := rerootDensity T t (p:=p) (q:=q) distinct (ti ▸ ut) (tj ▸ vt) dense (by
      intro a at' ends b ab
      by_cases bt : b ∈ T
      · exact .inl bt
      right
      have xb := (mem_vertexBoundary _ _ _).mpr ⟨bt,a,at',ab⟩
      rcases eq_or_ne b p with rfl|bp
      · right; left; rw [onlyP at' ab.symm,ti,Sym2.eq_swap]
      rcases eq_or_ne b q with rfl|bq
      · right; right; rw [onlyQ at' ab.symm,tj,Sym2.eq_swap]
      exact .inl (roots ▸ zd (other xb bp bq)))
    simpa only [ti,tj] using aux
  have lightR : Light G R := fun X h => light X (h.trans (Finset.sdiff_subset.trans ta))
  obtain ⟨M⟩ := targets G t R sideR lightR (twoRootTarget t i j) (allowed_of_edge_count countR)
  intro s boundary
  have ns (a) : s a ∈ G.boundary U := boundary ((mem_roots _ _).mpr ⟨a,rfl⟩)
  have sout (a) : s a ∉ U := ((mem_vertexBoundary _ _ _).mp (ns a)).1
  let f : Fin 2 → Fin G.n := ![u,v]
  let g : Fin 2 → Fin G.n := ![p,q]
  have two : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
  have freePQ {w} (out : w ∉ T) (pair : w=p ∨ w=q) : w ∈ U ∧ w ∉ R ∧ w ∉ rootSet t := by
    refine ⟨Finset.mem_union_right _ (by simpa using pair),fun h => out (inR.mp h).1,?_⟩
    rw [roots]
    intro hz
    rcases Finset.mem_insert.mp hz with h|h
    · exact out (h ▸ ut)
    rcases Finset.mem_insert.mp h with h|h
    · exact out (h ▸ vt)
    · exact (Finset.mem_sdiff.mp h).2 (by simpa using pair)
  refine ⟨5,6,by decide,extendPrivateBags U R (Finset.sdiff_subset.trans Finset.subset_union_left)
    s t sout distinct f g ⟨ti.symm,tj.symm⟩ ?_ ?_ ?_ ?_ ?_ M⟩
  · intro k; rcases two k with rfl|rfl
    · exact up.symm
    · exact vq.symm
  · intro k; rcases two k with rfl|rfl
    · exact ⟨Finset.mem_union_left _ ut,fun h => (inR.mp h).2.1 rfl⟩
    · exact ⟨Finset.mem_union_left _ vt,fun h => (inR.mp h).2.2 rfl⟩
  · intro k; rcases two k with rfl|rfl
    · exact freePQ pout (.inl rfl)
    · exact freePQ qout (.inr rfl)
  · intro k l eq
    rcases two k with rfl|rfl <;> rcases two l with rfl|rfl
    · rfl
    · exact (pq.ne eq).elim
    · exact (pq.ne eq.symm).elim
    · rfl
  · intro a notZ k
    obtain ⟨out,w,wu,wa⟩ := (mem_vertexBoundary _ _ _).mp (ns a)
    have ap : s a ≠ p := fun eq => out (eq ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    have aq : s a ≠ q := fun eq => out (eq ▸ Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
    have at' : s a ∉ T := fun h => out (Finset.mem_union_left _ h)
    have ac : s a ∈ C := by
      rcases Finset.mem_union.mp wu with wt|pair
      · exact (notZ (roots ▸ zd (other ((mem_vertexBoundary _ _ _).mpr ⟨at',w,wt,wa⟩) ap aq))).elim
      rcases Finset.mem_insert.mp pair with rfl|otherEnd
      · exact ((nP _).mp wa).resolve_left aq |>.resolve_left (fun e => at' (e ▸ ut))
      obtain rfl := Finset.mem_singleton.mp otherEnd
      exact ((nQ _).mp wa).resolve_left ap |>.resolve_left (fun e => at' (e ▸ vt))
    rcases two k with rfl|rfl
    · exact (inC.mp ac).1.symm
    · exact (inC.mp ac).2.symm

/-- Lemma 4.5, applied to the blocker from Lemma 4.4. -/
theorem degreeFivePairBlockerImpossible (targets : RootedTargets)
    {r : Fin 5 ↪ Fin G.n} {A T : Finset (Fin G.n)}
    (side : Side G r A) (light : Light G A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card)
    (noHelper : ¬ ∃ a b, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot))
    (irreducible : ∀ Y ⊆ A, ¬LocallyReducible G Y)
    {p q : Fin G.n} (pa : p ∈ A) (qa : q ∈ A) (ta : T ⊆ A) (pq : G.graph.Adj p q)
    (degP : G.deg p = 5) (degQ : G.deg q = 5) (tri : G.trianglesOn p q = 3)
    (order : (G.boundary T).card = 5) (hp : p ∈ G.boundary T) (hq : q ∈ G.boundary T)
    (dense : density G T = 1) (miss : ∀ w ∈ T, G.graph.Adj p w → ¬G.graph.Adj q w) : False := by
  let U := T ∪ {p,q}
  have sub : U ⊆ A := Finset.union_subset ta (Finset.insert_subset pa (Finset.singleton_subset_iff.mpr qa))
  have nonempty : U.Nonempty := ⟨p,Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
  have model := degreeFivePairBoundaryHelpers targets A T light ta pq degP degQ tri order hp hq dense miss
  rcases HelperIsolator.fiveRootIsolator side light sub (internal U sub nonempty) model with h|⟨E,ea,_,red⟩
  · exact noHelper h
  · exact irreducible E ea red

/-- Adjacent degree-five nonroots of a minimum counterexample cannot have
exactly three common neighbours. -/
theorem degreeFivePairImpossible (targets : RootedTargets) (reduction : HelperReductions.RootedReduction)
    {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)} (min : HelperReductions.Minimal G r A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card)
    (low : ∀ Z ⊂ A, (G.boundary Z).card = 5 → density G Z ≤ 1)
    {p q : Fin G.n} (hp : p ∈ A) (hq : q ∈ A) (pq : G.graph.Adj p q)
    (degP : G.deg p = 5) (degQ : G.deg q = 5) (tri : G.trianglesOn p q = 3) : False := by
  classical
  have same {s : Fin G.n} (h : s ∈ A) (x) : (rootCompletion G r).graph.Adj s x ↔ G.graph.Adj s x :=
    ⟨fun edge => edge.elim id (fun b => (Finset.disjoint_left.mp min.1.1.disjoint h b.1).elim),Or.inl⟩
  have count : (rootCompletion G r).trianglesOn p q = G.trianglesOn p q := by
    unfold trianglesOn
    congr 1
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,same hp,same hq]
  obtain ⟨T,ss,_,order,pb,qb,dense,miss⟩ := HelperContraction.blocker pq min hp internal low (by omega)
  exact degreeFivePairBlockerImpossible targets min.1.1 min.1.2.1 internal min.1.2.2.2
    (HelperReductions.noReducible reduction min) hp hq (Finset.ssubset_iff_subset_ne.mp ss).1
    pq degP degQ tri order pb qb dense miss

/-- With four common neighbours, the pair itself has boundary of order four.
Together with the three-neighbour argument this gives the full bound. -/
theorem degreeFivePairCodegree (targets : RootedTargets) (reduction : HelperReductions.RootedReduction)
    {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)} (min : HelperReductions.Minimal G r A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card)
    (low : ∀ Z ⊂ A, (G.boundary Z).card = 5 → density G Z ≤ 1)
    {p q : Fin G.n} (hp : p ∈ A) (hq : q ∈ A) (pq : G.graph.Adj p q)
    (dp : G.deg p = 5) (dq : G.deg q = 5) : G.trianglesOn p q ≤ 2 := by
  classical
  let C := Finset.univ.filter (fun w => G.graph.Adj p w ∧ G.graph.Adj q w)
  have num : C.card = G.trianglesOn p q := rfl
  by_cases small : C.card ≤ 3
  · rw [num] at small
    rcases Nat.lt_or_eq_of_le small with lt | eq
    · exact Nat.le_of_lt_succ lt
    · exact (degreeFivePairImpossible targets reduction min internal low hp hq pq dp dq eq).elim
  have qp : q ∉ C := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
  have pp : p ∉ C := fun h => (Finset.mem_filter.mp h).2.1.ne rfl
  have np : insert q C = G.neighbours p := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ((mem_neighbours _ _ _).mpr pq)
      (fun w hw => (mem_neighbours _ _ _).mpr (Finset.mem_filter.mp hw).2.1))
    rw [Finset.card_insert_of_not_mem qp,card_neighbours,dp]
    omega
  have nq : insert p C = G.neighbours q := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset ((mem_neighbours _ _ _).mpr pq.symm)
      (fun w hw => (mem_neighbours _ _ _).mpr (Finset.mem_filter.mp hw).2.2))
    rw [Finset.card_insert_of_not_mem pp,card_neighbours,dq]
    omega
  let P : Finset (Fin G.n) := {p,q}
  have bd : G.boundary P ⊆ C := by
    intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    have o : w ≠ p ∧ w ≠ q := by simpa [P] using out
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact (Finset.mem_insert.mp (np ▸ (mem_neighbours _ _ _).mpr e)).resolve_left o.2
    · rw [Finset.mem_singleton.mp h] at e
      exact (Finset.mem_insert.mp (nq ▸ (mem_neighbours _ _ _).mpr e)).resolve_left o.1
  have five := internal P (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq))
    ⟨p,Finset.mem_insert_self _ _⟩
  have top := Finset.card_le_card bd
  have count := congrArg Finset.card np
  rw [Finset.card_insert_of_not_mem qp,card_neighbours,dp] at count
  omega

end C21.Graph.RootedSeparation

#print axioms C21.Graph.RootedSeparation.degreeFivePairCodegree
