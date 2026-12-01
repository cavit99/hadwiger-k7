import C21.HeavyLinkage
import C21.Restriction
import C21.SmallRooted
import C21.RootedDart

/-! Dense bifragments and the low-order separations of a minimum counterexample. -/
namespace C21.Graph.BilightGlobal

open RootedSeparation FragmentEnd

variable {G : Graph}

def PositiveShore (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  A.Nonempty ∧ (G.boundary A).card ≤ 5 ∧ 0 < density G A ∧
    ((G.boundary A).card = 5 → 2 ≤ density G A)

/-- Lemma 6.1(3) for all allowed boundary sizes, including mixed pairs. -/
theorem noPositivePair (targets : RootedTargets) (helpers : RootedHelpers)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (minimal : MinBad 7 G)
    {A B : Finset (Fin G.n)} (sep : G.Separated A B)
    (ha : PositiveShore G A) (hb : PositiveShore G B) : False := by
  have rev : G.Separated B A := ⟨sep.1.symm,fun _ h _ t e => sep.2 _ t _ h e.symm⟩
  obtain ⟨na,sa,da,ba⟩ := ha
  obtain ⟨nb,sb,db,bb⟩ := hb
  by_cases fa : (G.boundary A).card = 5
  · have a : ProperFiveFragment G A := ⟨na,fa,B,nb,sep⟩
    by_cases fb : (G.boundary B).card = 5
    · exact HeavyLinkage.noHeavy targets helpers extract reduction G minimal A B a
        ⟨nb,fb,A,na,rev⟩ sep (ba fa) (bb fb)
    · have lo := HeavyLinkage.exterior_light a (ba fa) helpers extract reduction minimal B
        (HeavyLinkage.inside_exterior sep) (by omega)
      omega
  · by_cases fb : (G.boundary B).card = 5
    · have lo := HeavyLinkage.exterior_light (show ProperFiveFragment G B from ⟨nb,fb,A,na,rev⟩)
        (bb fb) helpers extract reduction minimal A (HeavyLinkage.inside_exterior rev) (by omega)
      omega
    · have lo := light_opposite_positive minimal.1.2.1 sep (by omega) da B (fun _ h => h) (by omega)
      omega

/-- Restoring a vertex preserves positive density. A boundary that grows to
five acquires an extra incident edge, so its positive shore becomes heavy. -/
private theorem restoreShore (v : Fin G.n)
    (A : Finset (Fin (restriction G ({v}ᶜ)).n)) (ne : A.Nonempty)
    (small : ((restriction G ({v}ᶜ)).boundary A).card ≤ 4)
    (pos : 4 * A.card < (restriction G ({v}ᶜ)).incident A) :
    PositiveShore G (A.image (fun i => (label ({v}ᶜ) i).val)) := by
  classical
  let U : Finset (Fin G.n) := {v}ᶜ
  let H := restriction G U
  let f (i : Fin H.n) : Fin G.n := (label U i).val
  let B := A.image f
  let S := (H.boundary A).image f
  let I := (incidentEdges H.graph A).image (Sym2.map f)
  have fi : Function.Injective f := Subtype.val_injective.comp (label U).injective
  have avoid (i : Fin H.n) : f i ≠ v := fun eq =>
    Finset.mem_compl.mp (label U i).property (Finset.mem_singleton.mpr eq)
  have sub : G.boundary B ⊆ insert v S := by
    intro w hw
    by_cases hit : w = v
    · simp [hit]
    obtain ⟨j,hj⟩ := (label U).surjective ⟨w,Finset.mem_compl.mpr (fun h => hit (Finset.mem_singleton.mp h))⟩
    have jw : f j = w := congrArg Subtype.val hj
    obtain ⟨out,z,hz,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,(mem_vertexBoundary _ _ _).mpr
      ⟨fun ha => out (jw ▸ Finset.mem_image_of_mem f ha),i,hi,show G.graph.Adj (f i) (f j) by rwa [jw]⟩,jw⟩)
  have bound : (G.boundary B).card ≤ 5 := by
    have a := Finset.card_le_card sub
    have b := Finset.card_insert_le v S
    have c : S.card ≤ (H.boundary A).card := Finset.card_image_le
    change (H.boundary A).card ≤ 4 at small
    omega
  have countI : I.card = H.incident A := Finset.card_image_of_injective _ (Sym2.map.injective fi)
  have inG : I ⊆ incidentEdges G.graph B := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    induction p using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨edge,z,hz,hit⟩ := (mem_incidentEdges _ _ _).mp hp
      exact (mem_incidentEdges _ _ _).mpr ⟨edge,f z,Finset.mem_image_of_mem _ hz,
        Sym2.mem_map.mpr ⟨z,hit,rfl⟩⟩
  have bc : B.card = A.card := Finset.card_image_of_injective _ fi
  have le : H.incident A ≤ G.incident B := countI ▸ Finset.card_le_card inG
  change 4*A.card < H.incident A at pos
  refine ⟨ne.image f,bound,show 0 < density G B by unfold density; omega,?_⟩
  intro five
  have bv : v ∈ G.boundary B := by
    by_contra absent
    have sub' : G.boundary B ⊆ S := fun w hw => (Finset.mem_insert.mp (sub hw)).resolve_left
      (fun eq => absent (eq ▸ hw))
    have c := (Finset.card_le_card sub').trans (show S.card ≤ (H.boundary A).card from Finset.card_image_le)
    change (G.boundary B).card = 5 at five
    change (H.boundary A).card ≤ 4 at small
    omega
  obtain ⟨_,w,hw,wv⟩ := (mem_vertexBoundary _ _ _).mp bv
  have extra : s(w,v) ∈ incidentEdges G.graph B :=
    (mem_incidentEdges _ _ _).mpr ⟨wv,w,hw,Sym2.mem_mk_left _ _⟩
  have fresh : s(w,v) ∉ I := by
    rintro h
    obtain ⟨e,_,eq⟩ := Finset.mem_image.mp h
    have hit : v ∈ Sym2.map f e := eq ▸ Sym2.mem_mk_right w v
    obtain ⟨i,_,iv⟩ := Sym2.mem_map.mp hit
    exact avoid i iv
  have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨inG,fun same => fresh (same ▸ extra)⟩)
  change 2 ≤ density G B
  change I.card < G.incident B at strict
  unfold density
  omega

theorem min_deg_five (targets : RootedTargets) (helpers : RootedHelpers)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (minimal : MinBad 7 G)
    (v : Fin G.n) : 5 ≤ G.deg v := by
  classical
  by_contra low
  let U : Finset (Fin G.n) := {v}ᶜ
  let H := restriction G U
  let f (i : Fin H.n) : Fin G.n := (label U i).val
  have bilight : H.Bilight := by
    intro A B na nb sep sa sb pa pb
    have apart : G.Separated (A.image f) (B.image f) := by
      constructor
      · exact Finset.disjoint_left.mpr (by
          rintro w hw hb
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hb
          have inj : Function.Injective f := Subtype.val_injective.comp (label U).injective
          exact Finset.disjoint_left.mp sep.1 hi (inj eq ▸ hj))
      · rintro w hw z hz edge
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact sep.2 _ hi _ hj edge
    exact noPositivePair targets helpers extract reduction minimal apart
      (restoreShore v A na sa pa) (restoreShore v B nb sb pb)
  have count := restriction_count (G := G) {v}
  rw [incident_singleton_eq] at count
  have split := Finset.card_compl_add_card ({v} : Finset (Fin G.n))
  simp only [Finset.card_singleton,Fintype.card_fin] at split
  have size : H.n + 1 = G.n := split
  have old := SmallOrder.seven_le_order G minimal.1.1 minimal.1.2.2.1
  have dense := minimal.1.2.2.1
  change H.edges + G.deg v = G.edges at count
  exact minimal.2 H (.inl (by omega)) ⟨by omega,bilight,by omega,
    fun m => minimal.1.2.2.2 (m.trans (restriction_minor U))⟩


/-- A failure of five-connectivity in a minimum counterexample has a
minimum cut and a nonpositive shore, with the original minimum degree
on that shore and at least three vertices outside. -/
theorem minimumLowCut (minimal : MinBad 7 G) (degree : ∀ v, 5 ≤ G.deg v)
    (failure : ¬KConnected 5 G) :
    ∃ (k : ℕ) (A B : Finset (Fin G.n)), k ≤ 4 ∧ KConnected k G ∧
      A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧ (G.boundary A).card = k ∧
      density G A ≤ 0 ∧ 3 ≤ Aᶜ.card ∧
      (∀ Z ⊆ A, Z.Nonempty → k ≤ (G.boundary Z).card) := by
  classical
  have order := SmallOrder.seven_le_order G minimal.1.1 minimal.1.2.2.1
  let p (j : ℕ) := ∃ A B : Finset (Fin G.n), A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧
    (G.boundary A).card = j
  obtain ⟨X,W,nx,nw,sw,tiny⟩ : ∃ X W, Finset.Nonempty X ∧ Finset.Nonempty W ∧ G.Separated X W ∧
      (G.boundary X).card < 5 := by
    by_contra! none
    exact failure ⟨by omega,none⟩
  have existsK : ∃ k, p k := ⟨_,X,W,nx,nw,sw,rfl⟩
  let k := Nat.find existsK
  have small : k ≤ 4 := by
    have h := Nat.find_min' existsK (show p (G.boundary X).card from ⟨X,W,nx,nw,sw,rfl⟩)
    change k ≤ (G.boundary X).card at h
    omega
  have conn : KConnected k G := ⟨by omega,fun A B ha hb sep =>
    Nat.find_min' existsK (show p (G.boundary A).card from ⟨A,B,ha,hb,sep,rfl⟩)⟩
  obtain ⟨A,B,na,nb,sep,cut⟩ := Nat.find_spec existsK
  let C := (A ∪ G.boundary A)ᶜ
  have inc : B ⊆ C := HeavyLinkage.inside_exterior sep
  have nc : C.Nonempty := nb.mono inc
  have absent {c : Fin G.n} (hc : c ∈ C) : c ∉ A ∧ c ∉ G.boundary A := by simpa [C] using hc
  have ac : G.Separated A C :=
    ⟨Finset.disjoint_left.mpr (fun _ ha hc => (absent hc).1 ha),
     fun a ha c hc e => (absent hc).2 ((mem_vertexBoundary _ _ _).mpr ⟨(absent hc).1,a,ha,e⟩)⟩
  have ca : G.Separated C A := ⟨ac.1.symm,fun _ hc _ ha e => ac.2 _ ha _ hc e.symm⟩
  have cover : G.boundary C ⊆ G.boundary A := by
    intro v hv
    obtain ⟨out,c,hc,e⟩ := (mem_vertexBoundary _ _ _).mp hv
    by_contra no
    have outside : v ∉ A := fun ha => ac.2 _ ha _ hc e.symm
    exact out (Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim outside no))
  have cutC : (G.boundary C).card = k :=
    Nat.le_antisymm ((Finset.card_le_card cover).trans (le_of_eq cut)) (conn.2 C A nc na ca)
  have wrap (Y Z : Finset (Fin G.n)) (ny : Y.Nonempty) (nz : Z.Nonempty)
      (separated : G.Separated Y Z) (cy : (G.boundary Y).card = k) (dy : density G Y ≤ 0) :
      ∃ (k : ℕ) (A B : Finset (Fin G.n)), k ≤ 4 ∧ KConnected k G ∧
      A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧ (G.boundary A).card = k ∧
      density G A ≤ 0 ∧ 3 ≤ Aᶜ.card ∧ (∀ T ⊆ A, T.Nonempty → k ≤ (G.boundary T).card) := by
    obtain ⟨z,hz⟩ := nz
    have subset : G.graph.neighborFinset z ⊆ Yᶜ := by
      intro w hw
      exact Finset.mem_compl.mpr (fun h => separated.2 w h z hz (G.graph.mem_neighborFinset z w |>.mp hw).symm)
    have bound := Finset.card_le_card subset
    have deg := degree z
    change 5 ≤ (G.graph.neighborFinset z).card at deg
    exact ⟨k,Y,Z,small,conn,ny,⟨_,hz⟩,separated,cy,dy,by omega,fun T ht nt =>
      conn.2 T Z nt ⟨_,hz⟩ ⟨separated.1.mono_left ht,fun _ h => separated.2 _ (ht h)⟩⟩
  by_cases lo : density G A ≤ 0
  · exact wrap A C na nc ac cut lo
  · have light := light_opposite_positive minimal.1.2.1 ac (by omega) (by omega) C (fun _ h => h) (by omega)
    exact wrap C A nc na ca cutC light

/-- The only nonsingleton rooted targets needed at a minimum small cut are
the triangle and the four-rooted dart. A reducible shore keeps the entire
opposite shore and at least three vertices outside. -/
theorem five (targets : RootedTargets) (helpers : RootedHelpers)
    (extract : SmallRootExtraction) (reduction : MaximalReduction) (minimal : MinBad 7 G) :
    KConnected 5 G := by
  classical
  have degree := min_deg_five targets helpers extract reduction minimal
  by_contra bad
  obtain ⟨k,A,_,small,_,ha,_,_,card,low,retained,internal⟩ :=
    minimumLowCut minimal degree bad
  apply no_reducible reduction minimal A
  refine ⟨⟨ha,by omega,low,?_⟩,retained⟩
  by_cases tiny : k ≤ 2
  · exact .inl (SmallRooted.rootedAtMostTwo (by omega) ha (card.symm ▸ internal))
  by_cases three : k = 3
  · exact .inl (SmallRooted.rootedTriangle (by omega) ha (three ▸ internal) (fun x _ => (by decide : 4 ≤ 5).trans (degree x)))
  have four : k = 4 := by omega
  have two : 2 ≤ A.card := by
    by_contra one
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show A.card = 1 by have := Finset.card_pos.mpr ha; omega)
    have bd : G.boundary {v} = G.graph.neighborFinset v := by
      ext w
      rw [mem_vertexBoundary]
      simp [SimpleGraph.mem_neighborFinset,and_iff_right_of_imp (fun h : G.graph.Adj v w => h.ne.symm)]
    rw [eq,bd] at card
    have lower : 5 ≤ (G.graph.neighborFinset v).card := degree v
    omega
  exact .inr ⟨two,LocalRooted.rootedDart (by omega) two (four ▸ internal)⟩

end C21.Graph.BilightGlobal
