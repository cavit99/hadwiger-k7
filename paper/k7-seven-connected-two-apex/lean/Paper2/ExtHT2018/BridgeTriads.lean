module

public import Paper2.ExtHT2018.ExpandedCliques
public import Paper2.ExtHT2018.SplitRoutes
public import Paper2.ExtHT2018.Tripod

/-! Obstructions to assigning a whole bridge to a lifted face. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V} {D : Disks F}

/-- Trim the walk through a bridge to a path while retaining exactly its
two contacts with the subdivision. -/
theorem IsBridge.exists_attachment_path {S B : G.Subgraph} (hB : IsBridge S B)
    {x y : V} (hx : x ∈ B.verts ∩ S.verts) (hy : y ∈ B.verts ∩ S.verts) (hne : x ≠ y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ z ∈ p.dropLast.support, z ∈ S.verts → z = x := by
  classical
  obtain ⟨p,hp⟩ := hB.exists_attachment_walk hx hy hne
  let q := p.toPath
  refine ⟨q.val,q.property,fun z hz hS => ?_⟩
  have hmem := p.support_toPath_subset_support (Subdivision.support_prefix_mem q.val hne hz)
  have hnot := Subdivision.support_prefix_ne_end q.val q.property hne hz
  rw [← p.support_dropLast_concat (Walk.not_nil_of_ne hne),List.mem_append,List.mem_singleton] at hmem
  exact hp z (hmem.resolve_right hnot) hS

/-- When two different faces have at most two common vertices, three
vertices in a face identify it uniquely. -/
private theorem disk_eq_of_three (hD : DiskIntersections D)
    {C E : F.Subgraph} (hC : C ∈ D) (hE : E ∈ D) {a b c : U}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a ∈ C.verts ∩ E.verts) (hb : b ∈ C.verts ∩ E.verts)
    (hc : c ∈ C.verts ∩ E.verts) : C = E := by
  by_contra hn
  exact ((hD hC hE hn hab ha hb).2.2 c hc).elim hca hcb

/-- In a disk system with the edge intersection property on a graph
without a four-clique, any vertex set whose triples lie on faces
lies on a single face. Repetitions are allowed in the triple test. -/
theorem exists_disk_of_triples [Finite U] (hD : DiskIntersections D) (hDne : D.Nonempty)
    (hclique : ∀ S : Set U, F.IsClique S → S.ncard ≤ 3) {K : Set U}
    (hthree : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      ∃ C ∈ D, a ∈ C.verts ∧ b ∈ C.verts ∧ c ∈ C.verts) :
    ∃ C ∈ D, K ⊆ C.verts := by
  classical
  by_cases hK : K.Nonempty
  · obtain ⟨a,ha⟩ := hK
    by_cases hB : (K \ {a}).Nonempty
    · obtain ⟨b,hb,hba⟩ := hB
      by_cases hKthree : (K \ {a,b}).Nonempty
      · obtain ⟨c,hc,hcne⟩ := hKthree
        have hca : c ≠ a := fun e => hcne (Or.inl e)
        have hcb : c ≠ b := fun e => hcne (Or.inr e)
        obtain ⟨C,hC,haC,hbC,hcC⟩ := hthree a ha b hb c hc
        refine ⟨C,hC,fun d hd => ?_⟩
        by_contra hout
        have hda : d ≠ a := fun e => hout (e.symm ▸ haC)
        have hdb : d ≠ b := fun e => hout (e.symm ▸ hbC)
        have hdc : d ≠ c := fun e => hout (e.symm ▸ hcC)
        obtain ⟨P,hP,haP,hbP,hdP⟩ := hthree a ha b hb d hd
        obtain ⟨Q,hQ,haQ,hcQ,hdQ⟩ := hthree a ha c hc d hd
        obtain ⟨R,hR,hbR,hcR,hdR⟩ := hthree b hb c hc d hd
        have unique {E : F.Subgraph} (hE : E ∈ D)
            (haE : a ∈ E.verts) (hbE : b ∈ E.verts) (hcE : c ∈ E.verts)
            (hdE : d ∈ E.verts) : False :=
          hout ((disk_eq_of_three hD hC hE (Ne.symm hba) hca hcb
            ⟨haC,haE⟩ ⟨hbC,hbE⟩ ⟨hcC,hcE⟩).symm ▸ hdE)
        have hab := C.adj_sub (hD hC hP (fun e => hout (e.symm ▸ hdP)) (Ne.symm hba)
          ⟨haC,haP⟩ ⟨hbC,hbP⟩).1
        have hac := C.adj_sub (hD hC hQ (fun e => hout (e.symm ▸ hdQ)) hca.symm
          ⟨haC,haQ⟩ ⟨hcC,hcQ⟩).1
        have hbc := C.adj_sub (hD hC hR (fun e => hout (e.symm ▸ hdR)) hcb.symm
          ⟨hbC,hbR⟩ ⟨hcC,hcR⟩).1
        have had := P.adj_sub (hD hP hQ (fun e => unique hP haP hbP (e.symm ▸ hcQ) hdP)
          hda.symm ⟨haP,haQ⟩ ⟨hdP,hdQ⟩).1
        have hbd := P.adj_sub (hD hP hR (fun e => unique hP haP hbP (e.symm ▸ hcR) hdP)
          hdb.symm ⟨hbP,hbR⟩ ⟨hdP,hdR⟩).1
        have hcd := Q.adj_sub (hD hQ hR (fun e => unique hQ haQ (e.symm ▸ hbR) hcQ hdQ)
          hdc.symm ⟨hcQ,hcR⟩ ⟨hdQ,hdR⟩).1
        have hk : F.IsClique ({a,b,c,d} : Set U) := by
          rintro s (rfl | rfl | rfl | rfl) t (rfl | rfl | rfl | rfl) hne
          all_goals first
            | exact (hne rfl).elim
            | exact hab | exact hab.symm
            | exact hac | exact hac.symm
            | exact had | exact had.symm
            | exact hbc | exact hbc.symm
            | exact hbd | exact hbd.symm
            | exact hcd | exact hcd.symm
        have h := hclique _ hk
        rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hba,hca.symm,hda.symm]),
          Set.ncard_insert_of_notMem (by simp [hcb.symm,hdb.symm]),Set.ncard_pair hdc.symm] at h
        omega
      · obtain ⟨C,hC,h₁,h₂,_⟩ := hthree a ha b hb b hb
        refine ⟨C,hC,fun z hz => ?_⟩
        by_contra hn
        exact hKthree ⟨z,hz,fun he => hn (he.elim (fun e => e.symm ▸ h₁) (fun e => e.symm ▸ h₂))⟩
    · obtain ⟨C,hC,haC,_,_⟩ := hthree a ha a ha a ha
      refine ⟨C,hC,fun z hz => ?_⟩
      by_contra hn
      exact hB ⟨z,hz,fun e => hn (e.symm ▸ haC)⟩
  · obtain ⟨C,hC⟩ := hDne
    exact ⟨C,hC,fun z hz => (hK ⟨z,hz⟩).elim⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V} {D : Disks F}

private theorem isMinor_addTripod_of_connected (N : MinorModel F G) {J : Set V}
    (hJ : (G.induce J).Connected) (hdisj : ∀ a, Disjoint J (N.bag a))
    {feet : Set U} (hlink : ∀ a ∈ feet, ∃ x ∈ J, ∃ y ∈ N.bag a, G.Adj x y) :
    IsMinor (addTripod F feet) G := by
  let bag : Option U → Set V := fun a => a.elim J N.bag
  refine ⟨{bag := bag, connected := ?_, disjoint := ?_, contact := ?_}⟩
  · intro a
    cases a with
    | none => exact hJ
    | some a => exact N.connected a
  · intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some b => exact hdisj b
    | some a =>
      cases b with
      | none => exact (hdisj a).symm
      | some b => exact N.disjoint (fun e => hab (congrArg some e))
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => exact (h.ne rfl).elim
      | some b => exact hlink b ((addTripod_none_some _ _).mp h)
    | some a =>
      cases b with
      | none =>
        obtain ⟨x,hx,y,hy,h⟩ := hlink a ((addTripod_some_none _ _).mp h)
        exact ⟨y,hy,x,hx,h.symm⟩
      | some b => exact N.contact ((addTripod_some_some _ _ _).mp h)

private theorem carrier_ncard_le_two [Finite U] {M : Subdivision F G}
    {x : V} {X : Set U} (hX : M.Carrier x X) : X.ncard ≤ 2 := by
  cases hX with
  | branch _ _ => simp
  | segment e _ _ _ => rw [Set.ncard_pair e.ne]

/-- If all pairs of attachments of a bridge are confluent, either its
attachments lie on a single disk or a tripod minor has three pairwise
confluent feet lying on no common disk. The bags retain the chosen
carrier vertices throughout; no change of subdivision is needed. -/
theorem Subdivision.exists_disk_or_addTripod [Finite U] (M : Subdivision F G)
    (hD : DiskIntersections D) (hDne : D.Nonempty)
    (hcover : ∀ {a b}, F.Adj a b → ∃ C ∈ D, C.Adj a b)
    (hclique : ∀ S : Set U, F.IsClique S → S.ncard ≤ 3)
    {B : G.Subgraph} (hB : IsBridge (M.image ⊤) B)
    (hpair : ∀ x ∈ B.verts ∩ (M.image ⊤).verts, ∀ y ∈ B.verts ∩ (M.image ⊤).verts,
      Confluent (M.image '' D) x y) :
    (∃ C ∈ D, B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts) ∨
    ∃ a b c : U, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      Confluent D a b ∧ Confluent D b c ∧ Confluent D c a ∧
      (∀ C ∈ D, ¬ (a ∈ C.verts ∧ b ∈ C.verts ∧ c ∈ C.verts)) ∧
      IsMinor (addTripod F ({a,b,c} : Set U)) G := by
  classical
  let attach := B.verts ∩ (M.image ⊤).verts
  let K : Set U := {u | ∃ x ∈ attach, ∃ X, M.Carrier x X ∧ u ∈ X}
  have covers_pair {x y : V} (hx : x ∈ attach) (hy : y ∈ attach)
      {X Y : Set U} (hX : M.Carrier x X) (hY : M.Carrier y Y) :
      ∃ C ∈ D, X ∪ Y ⊆ C.verts := by
    obtain ⟨_,⟨C,hC,rfl⟩,hxC,hyC⟩ := hpair x hx y hy
    exact ⟨C,hC,union_subset (hX.subset_of_mem_image hxC) (hY.subset_of_mem_image hyC)⟩
  by_cases hthree : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K,
      ∃ C ∈ D, a ∈ C.verts ∧ b ∈ C.verts ∧ c ∈ C.verts
  · obtain ⟨C,hC,hK⟩ := exists_disk_of_triples hD hDne hclique hthree
    refine Or.inl ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨X,hX⟩ := M.exists_carrier hx.2
    have hsub : X ⊆ C.verts := fun u hu => hK ⟨x,hx,X,hX,hu⟩
    refine hX.mem_image hsub (fun a ha b hb hab => ?_)
    obtain ⟨E,hE,he⟩ := hcover hab
    by_cases h : C = E
    · exact h.symm ▸ he
    · exact (hD hC hE h hab.ne ⟨hsub ha,he.fst_mem⟩ ⟨hsub hb,he.snd_mem⟩).1
  · push Not at hthree
    obtain ⟨a,ha,b,hb,c,hc,hbad⟩ := hthree
    have confluent {u v : U} (hu : u ∈ K) (hv : v ∈ K) : Confluent D u v := by
      obtain ⟨x,hx,X,hX,hux⟩ := hu
      obtain ⟨y,hy,Y,hY,hvy⟩ := hv
      obtain ⟨C,hC,hsub⟩ := covers_pair hx hy hX hY
      exact ⟨C,hC,hsub (Or.inl hux),hsub (Or.inr hvy)⟩
    have hab : a ≠ b := by
      rintro rfl
      obtain ⟨C,hC,hac,hcc⟩ := confluent ha hc
      exact hbad C hC hac hac hcc
    have hbc : b ≠ c := by
      rintro rfl
      obtain ⟨C,hC,hac,hbc⟩ := confluent ha hb
      exact hbad C hC hac hbc hbc
    have hca : c ≠ a := by
      rintro rfl
      obtain ⟨C,hC,hac,hbc⟩ := confluent ha hb
      exact hbad C hC hac hbc hac
    let R : Set U := {a,b,c}
    have hR : R ⊆ K := by rintro _ (rfl | rfl | rfl) <;> assumption
    have hcard : R.ncard = 3 := by
      change ({a,b,c} : Set U).ncard = 3
      rw [Set.ncard_insert_of_notMem (by simp [hab,hca.symm]),Set.ncard_pair hbc]
    have no_pair_cover {x y : V} (hx : x ∈ attach) (hy : y ∈ attach)
        {X Y : Set U} (hX : M.Carrier x X) (hY : M.Carrier y Y) : ¬ R ⊆ X ∪ Y := by
      intro hsub
      obtain ⟨C,hC,hCsub⟩ := covers_pair hx hy hX hY
      exact hbad C hC (hCsub (hsub (Or.inl rfl)))
        (hCsub (hsub (Or.inr (Or.inl rfl)))) (hCsub (hsub (Or.inr (Or.inr rfl))))
    have only_root {x : V} (hx : x ∈ attach) {X : Set U} (hX : M.Carrier x X)
        {u v : U} (huX : u ∈ X) (hvX : v ∈ X) (hu : u ∈ R) (huv : u ≠ v) : v ∉ R := by
      intro hv
      have hn : ¬ R ⊆ X := by
        intro h
        have hs := Set.ncard_le_ncard h
        have hx := carrier_ncard_le_two hX
        omega
      obtain ⟨w,hw,hwn⟩ := Set.not_subset.mp hn
      have hwu : w ≠ u := fun e => hwn (e.symm ▸ huX)
      have hwv : w ≠ v := fun e => hwn (e.symm ▸ hvX)
      obtain ⟨y,hy,Y,hY,hwY⟩ := hR hw
      have hsub : ({u,v,w} : Set U) ⊆ R := by
        rintro _ (rfl | rfl | rfl) <;> assumption
      have hs : ({u,v,w} : Set U).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [huv,hwu.symm]),Set.ncard_pair hwv.symm]
      have he := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard,hs])
      apply no_pair_cover hx hy hX hY
      rw [← he]
      rintro _ (rfl | rfl | rfl)
      · exact Or.inl huX
      · exact Or.inl hvX
      · exact Or.inr hwY
    apply Or.inr
    refine ⟨a,b,c,hab,hbc,hca,confluent ha hb,confluent hb hc,confluent hc ha,
      fun C hC h => hbad C hC h.1 h.2.1 h.2.2,?_⟩
    rcases hB with ⟨x,hx,y,hy,_,_,hverts,_⟩ | ⟨C,hverts,_⟩
    · obtain ⟨X,hX⟩ := M.exists_carrier hx
      obtain ⟨Y,hY⟩ := M.exists_carrier hy
      have hx' : x ∈ attach := ⟨hverts.symm ▸ (Or.inl rfl : x ∈ ({x,y} : Set V)),hx⟩
      have hy' : y ∈ attach := ⟨hverts.symm ▸ (Or.inr rfl : y ∈ ({x,y} : Set V)),hy⟩
      exfalso
      apply no_pair_cover hx' hy' hX hY
      intro u hu
      obtain ⟨z,hz,Z,hZ,huZ⟩ := hR hu
      have hz' : z ∈ ({x,y} : Set V) := hverts ▸ hz.1
      rcases hz' with rfl | rfl
      · exact Or.inl (hZ.unique hX ▸ huZ)
      · exact Or.inr (hZ.unique hY ▸ huZ)
    · let J := (Subtype.val : ((M.image ⊤).vertsᶜ : Set V) → V) '' C.supp
      have hOff {z : V} (hz : z ∈ J) : z ∉ (M.image ⊤).verts := by
        obtain ⟨w,_,rfl⟩ := hz
        exact w.property
      have hJ : (G.induce J).Connected :=
        (show C.toSimpleGraph ≃g G.induce J from
          ⟨Equiv.Set.image Subtype.val C.supp Subtype.val_injective,fun {_ _} => Iff.rfl⟩).connected_iff.mp
          C.connected_toSimpleGraph
      let code := Finite.equivFin U
      let priority (u : U) : ℕ := if u ∈ R then 0 else Nat.card U
      let rank (u : U) : ℕ := priority u + (code u).val
      have hinj : Function.Injective rank := by
        intro a b he
        have ha := (code a).isLt
        have hb := (code b).isLt
        change priority a + (code a).val = priority b + (code b).val at he
        apply code.injective
        apply Fin.ext
        by_cases ha' : a ∈ R <;> by_cases hb' : b ∈ R <;>
          simp only [priority,ha',hb',ite_true,ite_false] at he <;> omega
      let _ : LinearOrder U := LinearOrder.lift' rank hinj
      obtain ⟨N,hN,hsegment⟩ := M.exists_minorModel_ordered
      apply isMinor_addTripod_of_connected N hJ
      · intro u
        rw [Set.disjoint_left]
        exact fun z hz hn => hOff hz ((hN u).2 hn)
      · intro u hu
        change u ∈ R at hu
        obtain ⟨x,hx,X,hX,huX⟩ := hR hu
        have hNx : x ∈ N.bag u := by
          refine hX.mem_bag N (fun w => (hN w).1) hsegment huX (fun v hv huv => ?_)
          have hvR := only_root hx hX huX hv hu huv
          have hult := (code u).isLt
          change rank u < rank v
          simp only [rank,priority,hu,hvR,ite_true,ite_false]
          omega
        have hx' : x ∈ J ∪ {z ∈ (M.image ⊤).verts | ∃ w ∈ J, G.Adj z w} :=
          hverts ▸ hx.1
        obtain ⟨z,hz,hxz⟩ := (hx'.resolve_left (fun h => hOff h hx.2)).2
        exact ⟨z,hz,x,hNx,hxz.symm⟩

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}

/-- Pairwise confluent attachments on a Klein expansion admit a
whole-bridge assignment unless the host has a tripod minor over that
expansion with feet on no common lifted face. -/
theorem fixed_mesh_bridge_assignment_or_tripod
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (M : Subdivision A.graph G)
    (hshared : ∀ B : G.Subgraph, IsBridge (M.image ⊤) B →
      ∀ x ∈ B.verts ∩ (M.image ⊤).verts, ∀ y ∈ B.verts ∩ (M.image ⊤).verts,
        x ≠ y → Confluent (M.image '' A.disks) x y) :
    (∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      ∀ B, assign B ∈ M.image '' A.disks ∧ B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts) ∨
    ∃ a b c : A.Vertex, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      Confluent A.disks a b ∧ Confluent A.disks b c ∧ Confluent A.disks c a ∧
      (∀ C ∈ A.disks, ¬ (a ∈ C.verts ∧ b ∈ C.verts ∧ c ∈ C.verts)) ∧
      IsMinor (addTripod A.graph ({a,b,c} : Set A.Vertex)) G := by
  classical
  by_cases htri : ∃ a b c : A.Vertex, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      Confluent A.disks a b ∧ Confluent A.disks b c ∧ Confluent A.disks c a ∧
      (∀ C ∈ A.disks, ¬ (a ∈ C.verts ∧ b ∈ C.verts ∧ c ∈ C.verts)) ∧
      IsMinor (addTripod A.graph ({a,b,c} : Set A.Vertex)) G
  · exact Or.inr htri
  apply Or.inl
  obtain ⟨hC,hcover,_,_⟩ := triangular_disks (j := 4) le_rfl
  obtain ⟨hfinite,_⟩ := circuits_of_conforming_expansion hexp hC
  let _ : Finite A.Vertex := hfinite
  have hcover' := (circuit_double_cover_of_expansion hexp hC hcover).2
  have cover {a b : A.Vertex} (h : A.graph.Adj a b) : ∃ C ∈ A.disks, C.Adj a b := by
    have hn := hcover' s(a,b) h
    obtain ⟨C,hC⟩ := Set.nonempty_of_ncard_ne_zero
      (s := {C ∈ A.disks | s(a,b) ∈ C.edgeSet}) (by rw [hn]; decide)
    exact ⟨C,hC.1,hC.2⟩
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  obtain ⟨_,hdeg⟩ := finite_minDegree_of_expansion hexp hmin
  have through {a : A.Vertex} : ∃ C ∈ A.disks, a ∈ C.verts := by
    have hd : 3 ≤ (A.graph.neighborSet a).ncard := hdeg a
    obtain ⟨b,hb⟩ := Set.nonempty_of_ncard_ne_zero (s := A.graph.neighborSet a) (by omega)
    obtain ⟨C,hC,h⟩ := cover hb
    exact ⟨C,hC,h.fst_mem⟩
  obtain ⟨a⟩ := (exists_expansionProjection hexp).elim fun P =>
    (P.connected (0,0)).nonempty.map Subtype.val
  obtain ⟨C₀,hC₀,_⟩ := through (a := a)
  have pair {B : G.Subgraph} (hB : IsBridge (M.image ⊤) B)
      (x : V) (hx : x ∈ B.verts ∩ (M.image ⊤).verts)
      (y : V) (hy : y ∈ B.verts ∩ (M.image ⊤).verts) :
      Confluent (M.image '' A.disks) x y := by
    by_cases hxy : x = y
    · subst y
      obtain ⟨X,hX⟩ := M.exists_carrier hx.2
      have h : ∃ C ∈ A.disks, x ∈ (M.image C).verts := by
        cases hX with
        | branch a ha =>
          obtain ⟨C,hC,hCa⟩ := through (a := a)
          exact ⟨C,hC,Or.inl ⟨a,hCa,ha.symm⟩⟩
        | segment hab hx _ _ =>
          obtain ⟨C,hC,hCab⟩ := cover hab
          exact ⟨C,hC,Or.inr ⟨_,_,hCab,hx⟩⟩
      obtain ⟨C,hC,hCx⟩ := h
      exact ⟨M.image C,⟨C,hC,rfl⟩,hCx,hCx⟩
    · exact hshared B hB x hx y hy hxy
  have disks (B : {B : G.Subgraph // IsBridge (M.image ⊤) B}) :=
    (M.exists_disk_or_addTripod (diskIntersections_of_expansion hexp triangular_diskIntersections)
      ⟨C₀,hC₀⟩ cover (fun _ hS => fixed_mesh_expansion_clique_le_three hexp hS)
      B.property (pair B.property)).resolve_right htri
  choose C hC hsub using disks
  exact ⟨fun B => M.image (C B),fun B => ⟨⟨C B,hC B,rfl⟩,hsub B⟩⟩

end Paper2.Surfaces.KleinSquareMesh
