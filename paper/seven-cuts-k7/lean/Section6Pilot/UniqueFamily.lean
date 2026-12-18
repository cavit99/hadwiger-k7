import Section6Pilot.Family
import PaperFour.AllGlue
import PaperFour.UniqueNeighbourIsolateSplitCriticalSix

/-! The unique_neighbour clause of supplement/rules.py, on actual terminal
partitions. The triple V is the one tested against the singleton y. -/
namespace Section6Pilot.UniqueFamily
open C21 C21.Graph Finset Section6Pilot.Family
open scoped Classical

private theorem normalize {a b c : Fin 6} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ σ : Equiv.Perm (Fin 6), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 := by
  obtain ⟨σ,h⟩ := PaperFour.AllGlue.exists_equiv_carry
    (![a,b,c] : Fin 3 → Fin 6) ![0,1,2] univ (by
      intro i _ j _
      fin_cases i <;> fin_cases j <;>
        simp [ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc])
  exact ⟨σ,h 0 (mem_univ _),h 1 (mem_univ _),h 2 (mem_univ _)⟩

private theorem split_blocks (w : Fin 7 → Fin 6) (U V : Finset (Fin 7)) (y r : Fin 7)
    (hu : U.Nonempty) (hv : (V.erase r).Nonempty)
    (cov : ∀ i, i ∈ U ∨ i ∈ V ∨ i = y)
    (wu : ∀ i ∈ U, w i = 0) (wv : ∀ i ∈ V.erase r, w i = 1)
    (wy : w y = 2) (wr : w r ∈ ({3,4,5} : Finset (Fin 6))) :
    blocks w = {U,{y},{r},V.erase r} := by
  have nr : w r ≠ 0 ∧ w r ≠ 1 ∧ w r ≠ 2 := by
    revert wr
    generalize w r = d
    fin_cases d <;> decide
  have cases' (i) : i ∈ U ∨ i ∈ V.erase r ∨ i = y ∨ i = r := by
    rw [mem_erase]
    specialize cov i
    tauto
  have im : univ.image w = {0,2,w r,1} := by
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    ext c
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      rcases cases' i with h|h|rfl|rfl
      · exact .inl (wu _ h)
      · exact .inr (.inr (.inr (wv _ h)))
      · exact .inr (.inl wy)
      · exact .inr (.inr (.inl rfl))
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨u,wu _ hu⟩
      · exact ⟨y,wy⟩
      · exact ⟨r,rfl⟩
      · exact ⟨v,wv _ hv⟩
  have fibres (i) : (w i = 0 ↔ i ∈ U) ∧ (w i = 2 ↔ i = y) ∧
      (w i = w r ↔ i = r) ∧ (w i = 1 ↔ i ∈ V.erase r) := by
    specialize wu i
    specialize wv i
    specialize cases' i
    grind
  have h0 : univ.filter (fun i => w i = 0) = U := by ext i; simp [(fibres i).1]
  have h2 : univ.filter (fun i => w i = 2) = {y} := by ext i; simp [(fibres i).2.1]
  have hr : univ.filter (fun i => w i = w r) = {r} := by ext i; simp [(fibres i).2.2.1]
  have h1 : univ.filter (fun i => w i = 1) = V.erase r := by ext i; simp [(fibres i).2.2.2]
  simp only [blocks,im,image_insert,image_singleton,h0,h2,hr,h1]

variable {G : Graph} {T A B : Finset (Fin G.n)}

/-- Either side can be A; either triple can be V.  The cardinalities and
the singleton-neighbour test are the guards. The remaining partition
properties follow from the antecedent membership literal. -/
theorem unique_neighbour (t : Fin 7 ≃ ↥T)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (U V : Finset (Fin 7)) (y x : Fin 7) (cu : U.card = 3) (cv : V.card = 3)
    (hx : x ∈ V) (near : ∀ i ∈ V, G.graph.Adj (t i) (t y) ↔ i = x)
    (start : {U,V,{y}} ∈ family G t A) :
    ∃ r ∈ V.erase x, {U,{y},{r},V.erase r} ∈ family G t A := by
  let e : Fin 7 → Fin G.n := fun i => t i
  have inj : Function.Injective e := fun _ _ h => t.injective (Subtype.ext h)
  obtain ⟨f,hf,he⟩ := start
  let w := fun i => f (e i)
  change blocks w = {U,V,{y}} at he
  have cov (i) : i ∈ U ∨ i ∈ V ∨ i = y := by
    obtain ⟨s,hs,hi,_⟩ := (same_block w i i).mpr rfl
    simp only [he,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact .inl hi
    · exact .inr (.inl hi)
    · exact .inr (.inr (mem_singleton.mp hi))
  have uv : U ≠ V := by
    intro h
    have sub : univ ⊆ insert y V := by
      intro i _
      specialize cov i
      rw [h] at cov
      rw [mem_insert]
      tauto
    have le := (card_le_card sub).trans (card_insert_le ..)
    simp [cv] at le
  have fibre (s) (hs : s ∈ ({U,V,{y}} : Finset (Finset (Fin 7)))) :
      ∃ c, ∀ i, i ∈ s ↔ w i = c := by
    rw [← he] at hs
    obtain ⟨c,_,rfl⟩ := mem_image.mp hs
    exact ⟨c,fun i => by simp⟩
  obtain ⟨a,ua⟩ := fibre U (by simp)
  obtain ⟨b,vb⟩ := fibre V (by simp)
  obtain ⟨c,yc⟩ := fibre {y} (by simp)
  have ab : a ≠ b := fun h => uv (by ext i; rw [ua,vb,h])
  have ac : a ≠ c := by
    intro h
    have eq : U = {y} := by ext i; rw [ua,yc,h]
    simp [eq] at cu
  have bc : b ≠ c := by
    intro h
    have eq : V = {y} := by ext i; rw [vb,yc,h]
    simp [eq] at cv
  have cy : w y = c := (yc y).mp (by simp)
  have yv : y ∉ V := fun h => bc (((vb y).mp h).symm.trans cy)
  obtain ⟨σ,sa,sb,sc⟩ := normalize ab ac bc
  let g := σ ∘ f
  have gu : ∀ u ∈ U.image e, g u = 0 := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    exact (congrArg σ ((ua i).mp hi)).trans sa
  have gv : ∀ i ∈ V, g (e i) = 1 :=
    fun i hi => (congrArg σ ((vb i).mp hi)).trans sb
  have gy : g (e y) = 2 := (congrArg σ cy).trans sc
  have hg : ∀ a ∈ A ∪ T, ∀ b ∈ A ∪ T, G.graph.Adj a b → g a ≠ g b :=
    fun a ha' b hb' h => σ.injective.ne (hf a ha' b hb' h)
  obtain ⟨p,q,pq,hpair⟩ := card_eq_two.mp
    (show (V.erase x).card = 2 by rw [card_erase_of_mem hx,cv])
  have hp := mem_erase.mp (show p ∈ V.erase x by simp [hpair])
  have hq := mem_erase.mp (show q ∈ V.erase x by simp [hpair])
  have yn (i) (hi : i ∈ V) : i ≠ y := fun h => yv (h ▸ hi)
  have nd : [e p,e q,e x,e y].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨inj.ne pq,inj.ne hp.1,inj.ne (yn _ hp.2)⟩,
      ⟨inj.ne hq.1,inj.ne (yn _ hq.2)⟩,inj.ne (yn _ hx),id,List.nodup_nil⟩
  let W : Finset (Fin G.n) := {e p,e q,e x,e y}
  have casesW (z) : z ∈ W ↔ (∃ i ∈ V, e i = z) ∨ z = e y := by
    simp only [W,mem_insert,mem_singleton]
    constructor
    · rintro (rfl|rfl|rfl|rfl)
      · exact .inl ⟨p,hp.2,rfl⟩
      · exact .inl ⟨q,hq.2,rfl⟩
      · exact .inl ⟨x,hx,rfl⟩
      · exact .inr rfl
    · rintro (⟨i,hi,rfl⟩|rfl)
      · by_cases ix : i = x
        · exact .inr (.inr (.inl (congrArg e ix)))
        have h := mem_erase.mpr ⟨ix,hi⟩
        simp only [hpair,mem_insert,mem_singleton] at h
        rcases h with rfl|rfl <;> simp
      · simp
  have part : T = U.image e ∪ W := by
    ext z
    rw [mem_union,casesW]
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := t.surjective ⟨z,hz⟩
      have eq : e i = z := congrArg Subtype.val hi
      rcases cov i with h|h|rfl
      · exact .inl (mem_image.mpr ⟨i,h,eq⟩)
      · exact .inr (.inl ⟨i,h,eq⟩)
      · exact .inr (.inr eq.symm)
    · rintro (hz|⟨i,_,rfl⟩|rfl)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hz
        exact (t i).property
      · exact (t i).property
      · exact (t y).property
  have dis : Disjoint (U.image e) W := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    have h := gu z hz
    rcases (casesW z).mp hw with ⟨i,hi,rfl⟩|rfl
    · simp [gv i hi] at h
    · simp [gy] at h
  have edge : ∀ a ∈ W, ∀ b ∈ W, G.graph.Adj a b →
      ({a,b} : Finset _) = {e x,e y} := by
    intro z hz u hu h
    rcases (casesW z).mp hz with ⟨i,hi,rfl⟩|rfl <;>
      rcases (casesW u).mp hu with ⟨j,hj,rfl⟩|rfl
    · exact (hg _ (mem_union_right _ (t i).property) _ (mem_union_right _ (t j).property)
        h ((gv i hi).trans (gv j hj).symm)).elim
    · rw [(near i hi).mp h]
    · rw [(near j hj).mp h.symm,pair_comm]
    · exact (h.ne rfl).elim
  have gv' : ∀ z ∈ ({e p,e q,e x} : Finset _), g z = 1 := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact gv _ hp.2
    · exact gv _ hq.2
    · exact gv _ hx
  obtain ⟨z,hz,d,hd,du,dy,dv,dz⟩ :=
    PaperFour.UniqueNeighbourIsolateSplitCriticalSix.unique_neighbour_isolate_split_critical_six
      G T A B (U.image e) (e p) (e q) (e x) (e y) g crit conn sep cut ha hb nd part dis
      ((card_image_of_injective _ inj).trans cu) alpha ((near x hx).mpr rfl) edge hg gu gv' gy
  obtain ⟨r,hr,rfl⟩ : ∃ r ∈ V.erase x, e r = z := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨p,by simp [hpair],rfl⟩
    · exact ⟨q,by simp [hpair],rfl⟩
  refine ⟨r,hr,d,hd,split_blocks (fun i => d (e i)) U V y r
    (card_pos.mp (by omega)) ⟨x,mem_erase.mpr ⟨(mem_erase.mp hr).1.symm,hx⟩⟩
    cov (fun i hi => du _ (mem_image_of_mem e hi)) ?_ dy dz⟩
  intro i hi
  obtain ⟨ir,iv⟩ := mem_erase.mp hi
  apply dv
  refine mem_erase.mpr ⟨inj.ne ir,?_⟩
  by_cases ix : i = x
  · simp [ix]
  have h := mem_erase.mpr ⟨ix,iv⟩
  simp only [hpair,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> simp

/-- Literal guard from rules.py: filter V by failure of pair stability,
check length one, then range over the remaining two labels. -/
theorem guarded (t : Fin 7 ≃ ↥T)
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (U V : Finset (Fin 7)) (y : Fin 7) (cu : U.card = 3) (cv : V.card = 3) :
    let stable := fun s : Finset (Fin 7) =>
      ∀ i ∈ s, ∀ j ∈ s, ¬ G.graph.Adj (t i) (t j)
    let near := V.filter fun i => ¬ stable {i,y}
    near.card = 1 → {U,V,{y}} ∈ family G t A →
      ∃ r ∈ V \ near, {U,{y},{r},V.erase r} ∈ family G t A := by
  intro stable near one start
  obtain ⟨x,ex⟩ := card_eq_one.mp one
  have hx : x ∈ V := (mem_filter.mp (show x ∈ near by simp [ex])).1
  have test (i) (hi : i ∈ V) : G.graph.Adj (t i) (t y) ↔ i = x := by
    constructor
    · intro h
      have mem : i ∈ near := mem_filter.mpr ⟨hi,fun s => s i (by simp) y (by simp) h⟩
      simpa [ex] using mem
    · rintro rfl
      have n : ¬ stable {i,y} := (mem_filter.mp (show i ∈ near by simp [ex])).2
      by_contra h
      apply n
      intro a ha' b hb' edge
      simp only [mem_insert,mem_singleton] at ha' hb'
      rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
      · exact edge.ne rfl
      · exact h edge
      · exact h edge.symm
      · exact edge.ne rfl
  obtain ⟨r,hr,h⟩ := unique_neighbour t crit conn sep cut ha hb alpha U V y x cu cv hx test start
  exact ⟨r,mem_sdiff.mpr ⟨(mem_erase.mp hr).2,by simpa [ex] using (mem_erase.mp hr).1⟩,h⟩

#check guarded
#print axioms guarded
#check unique_neighbour
#print axioms unique_neighbour
end Section6Pilot.UniqueFamily
