import Section6Pilot.StableEnd
namespace Section6Pilot.StableEnd
open C21 C21.Graph Finset
open scoped Classical
variable {G : Graph} {A B T U R : Finset (Fin G.n)} {p q z t : Fin G.n}
  {f e : Fin G.n → Fin 6}

-- A component of A sees every terminal by 7-connectivity.
-- Adapted from PairRuleMarkedMatchingPathFrame.
private theorem marked_matching_terminal_paths
    (G : Graph) (T A B : Finset (Fin G.n))
    (hconn : KConnected 7 G) (hsep : G.Separated A B)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : T.card = 7) :
    ∀ s ∈ T, ∀ t ∈ T, ∃ x ∈ A, ∃ y ∈ A,
      G.graph.Adj s x ∧ Within G.graph (fun w => w ∈ A) x y ∧ G.graph.Adj y t := by
  classical
  obtain ⟨a, ha⟩ := hA
  let C := A.filter (fun v => Within G.graph (fun w => w ∈ A) a v)
  have hc (v : Fin G.n) :
      v ∈ C ↔ v ∈ A ∧ Within G.graph (fun w => w ∈ A) a v := by
    simp only [C, Finset.mem_filter]
  have hCA : C ⊆ A := fun v hv => ((hc v).mp hv).1
  have hC : C.Nonempty := ⟨a, (hc a).mpr ⟨ha, Within.refl ha⟩⟩
  have hCB : G.Separated C B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro v hvC hvB
      exact Finset.disjoint_left.mp hsep.1 (hCA hvC) hvB
    · intro x hx y hy
      exact hsep.2 x (hCA hx) y hy
  have hsub : G.boundary C ⊆ T := by
    intro v hv
    obtain ⟨hvC, x, hxC, e⟩ := PaperFour.Bundle.boundary_mem_iff.mp hv
    apply (hpart v).mpr
    refine ⟨?_, ?_⟩
    · intro hvA
      exact hvC ((hc v).mpr ⟨hvA, Within.step ((hc x).mp hxC).2 e hvA⟩)
    · intro hvB
      exact hCB.2 x hxC v hvB e
  have hlarge : 7 ≤ (G.boundary C).card := hconn.2 C B hC hB hCB
  have hbd : G.boundary C = T :=
    Finset.eq_of_subset_of_card_le hsub (hT.symm ▸ hlarge)
  intro s hs t ht
  have hsbd : s ∈ G.boundary C := hbd.symm ▸ hs
  have htbd : t ∈ G.boundary C := hbd.symm ▸ ht
  obtain ⟨_, x, hx, ex⟩ := PaperFour.Bundle.boundary_mem_iff.mp hsbd
  obtain ⟨_, y, hy, ey⟩ := PaperFour.Bundle.boundary_mem_iff.mp htbd
  exact ⟨x, hCA hx, y, hCA hy, ex.symm,
    (((hc x).mp hx).2.reverse).trans ((hc y).mp hy).2, ey⟩

/-- The three alternatives, with a single B-witness throughout the chosen
alternative and the same pair in the two A-witnesses and the B-witness. -/
def Outcomes (G : Graph) (A B T U : Finset (Fin G.n)) (p q z t : Fin G.n) :=
  ∃ b, ExactEnd G B T U p q z t b ∧
    (((∀ u ∈ U, ∀ v ∈ U, b u = b v) ∧ ∀ u ∈ U, b u ≠ b t) ∨
     (∃ d ∈ U, Both G (A ∪ T) U p q z t (single d) ∧
       ∀ u ∈ U.erase d, ∀ v ∈ U.erase d, b u = b v) ∨
     ((∀ d ∈ U, Both G (A ∪ T) U p q z t (single d)) ∧
       ∃ r, Set.InjOn r (↑U : Set (Fin G.n)) ∧ Both G (A ∪ T) U p q z t r))

theorem outcomes (hc : U.card = 3) (res : Result G A B T U p q z t) :
    Outcomes G A B T U p q z t := by
  obtain ⟨b,hb,alt⟩ := res
  refine ⟨b,hb,alt.imp_right (Or.imp_right ?_)⟩
  intro all
  let E : (↑U : Type _) ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa using hc)
  let r : Fin G.n → Fin 6 := fun x => if hx : x ∈ U then
    Fin.castLE (by decide : 3 ≤ 6) (E ⟨x,hx⟩) else 0
  refine ⟨fun d _ => all (single d),r,?_,all r⟩
  intro x hx y hy he
  change x ∈ U at hx
  change y ∈ U at hy
  simp only [r,dite_eq_left hx,dite_eq_left hy] at he
  have hval : (E ⟨x,hx⟩).val = (E ⟨y,hy⟩).val := congrArg (fun i : Fin 6 => i.val) he
  exact congrArg Subtype.val (E.injective (Fin.ext hval))

set_option maxHeartbeats 1000000 in
/-- Revised Lemma stable-end. Inputs are the actual split f, reversal e
and surviving spare paths, as furnished by the reversible split lemma.
The singleton of T outside U,V is named z (y in the manuscript). -/
theorem stable_end {V : Finset (Fin G.n)}
    (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (split : T = U ∪ V ∪ {z}) (hu : U.card = 3) (hv : V.card = 3)
    (dis : Disjoint U V) (hz : z ∉ U ∪ V)
    (alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (ht : t ∈ V) (stable : G.graph.IsIndepSet (↑(insert z (V.erase t)) : Set (Fin G.n)))
    (orig : Good G (A ∪ T) f) (back : Good G (A ∪ T) e)
    (zero : ∀ u ∈ U, f u = 0) (one : ∀ v ∈ V, e v = 1)
    (ez : e z = 2) (fz : f z = 2) (ft : f t = 3)
    (fp : ∀ v ∈ V.erase t, f v = 1)
    (rev : ∀ w ∈ A ∪ T, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w))
    (hR : R ⊆ A ∪ T) (hr : R ∩ T = V.erase t) (rc : Conn G R)
    (col : ∀ r ∈ R, f r = 1 ∨ f r = 4)
    (path : ∀ a ∈ V.erase t, ∀ b ∈ V.erase t,
      Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 1 ∨ f w = 5)) a b) :
    G.graph.Adj z t ∧ ∃ p q, p ≠ q ∧ V.erase t = {p,q} ∧ Outcomes G A B T U p q z t := by
  classical
  have zV : z ∉ V := fun h => hz (mem_union_right _ h)
  have zU : z ∉ U := fun h => hz (mem_union_left _ h)
  have hT : T.card = 7 := by
    rw [split,union_singleton,card_insert_of_notMem hz,card_union_of_disjoint dis,hu,hv]
  have vT : V ⊆ T := by
    rw [split]; exact fun _ h => mem_union_left _ (mem_union_right _ h)
  have uT : U ⊆ T := by
    rw [split]; exact fun _ h => mem_union_left _ (mem_union_left _ h)
  have zT : z ∈ T := by rw [split]; simp
  have edge : G.graph.Adj z t := by
    obtain ⟨w,hw,adj⟩ := PaperFour.TripleDominate.triple_dominates G T alpha V vT hv
      (fun a ha b hb _ hadj => back a (mem_union_right _ (vT ha)) b (mem_union_right _ (vT hb))
        hadj ((one a ha).trans (one b hb).symm)) z (mem_sdiff.mpr ⟨zT,zV⟩)
    by_cases he : w = t
    · exact he ▸ adj
    exact (stable (show z ∈ insert z (V.erase t) from mem_insert_self _ _)
      (show w ∈ insert z (V.erase t) from mem_insert_of_mem (mem_erase.mpr ⟨he,hw⟩))
      adj.ne adj).elim
  obtain ⟨p,q,hpq,pair⟩ := card_eq_two.mp (show (V.erase t).card = 2 by
    rw [card_erase_of_mem ht,hv])
  have hp : p ∈ V.erase t := by rw [pair]; simp
  have hq : q ∈ V.erase t := by rw [pair]; simp
  refine ⟨edge,p,q,hpq,pair, outcomes hu ?_⟩
  have pV := (mem_erase.mp hp).2
  have qV := (mem_erase.mp hq).2
  have pz : p ≠ z := fun e => zV (e ▸ pV)
  have qz : q ≠ z := fun e => zV (e ▸ qV)
  have pt := (mem_erase.mp hp).1
  have qt := (mem_erase.mp hq).1
  have nd : [p,q,z,t].Nodup := by simp [hpq,pz,qz,pt,qt,edge.ne]
  have decomp : T = U ∪ {p,q,z,t} := by
    have hV : V = insert t {p,q} := by rw [← pair,insert_erase ht]
    rw [split,hV]
    ext x
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have dis' : Disjoint U {p,q,z,t} := by
    apply disjoint_left.mpr
    intro a ha hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact disjoint_left.mp dis ha pV
    · exact disjoint_left.mp dis ha qV
    · exact zU ha
    · exact disjoint_left.mp dis ha ht
  have reach : ∀ u ∈ U, Within G.graph (fun w => w ∈ (A ∪ T) \ {z,t}) u p := by
    have sub : A ⊆ (A ∪ T) \ {z,t} := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_union_left _ hx,?_⟩
      intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl
      · exact ((cut x).mp zT).1 hx
      · exact ((cut x).mp (vT ht)).1 hx
    intro u hu
    have un : u ∈ (A ∪ T) \ {z,t} := mem_sdiff.mpr ⟨mem_union_right _ (uT hu),
      fun he => disjoint_left.mp dis' hu (mem_insert_of_mem (mem_insert_of_mem he))⟩
    have pn : p ∈ (A ∪ T) \ {z,t} :=
      mem_sdiff.mpr ⟨mem_union_right _ (vT pV),by simp [pz,pt]⟩
    obtain ⟨a,ha',b,hb',ua,ab,bp⟩ := marked_matching_terminal_paths G T A B conn sep cut
      ha hb hT u (uT hu) p (vT pV)
    exact (((Within.refl un).step ua (sub ha')).trans (ab.mono (fun _ h => sub h))).step bp pn
  exact finish ⟨crit,sep,cut,nd,decomp,dis',hu,edge,orig,zero,fp p hp,fp q hq,fz,ft,
    back,one p pV,one q qV,ez,one t ht,rev,reach⟩ alpha (hr.trans pair) hR rc col (path p hp q hq)

#check stable_end
#print axioms stable_end
end Section6Pilot.StableEnd
