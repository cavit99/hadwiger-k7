import C21.BilightGlobal
import C21.DegreeSix
import C21.CoverageClosure
import C21.MappingVerification
import C21.TableVerification

/-! The minimum-order reduction at the five-connected equality threshold. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd SixConnectivity

variable {G : Graph}

/-- Only the order is minimized. In particular the induction hypothesis allows a
smaller five-connected minor to be the exceptional graph. -/
structure Minimal (G : Graph) : Prop where
  five : KConnected 5 G
  dense : 4 * G.n ≤ G.edges + 8
  free : ¬ IsMinor k7minus G.graph
  exception : ¬ Nonempty (G.graph ≃g crossPolytope)
  smaller : ∀ H : Graph, H.n < G.n → KConnected 5 H → 4 * H.n ≤ H.edges + 8 →
    IsMinor k7minus H.graph ∨ Nonempty (H.graph ≃g crossPolytope)

theorem of_no_minimal (none : ∀ G, ¬ Minimal G) (G : Graph) (five : KConnected 5 G)
    (dense : 4 * G.n ≤ G.edges + 8) :
    IsMinor k7minus G.graph ∨ Nonempty (G.graph ≃g crossPolytope) := by
  classical
  by_contra bad
  let P (n : ℕ) := ∃ H : Graph, H.n = n ∧ KConnected 5 H ∧ 4 * H.n ≤ H.edges + 8 ∧
    ¬ (IsMinor k7minus H.graph ∨ Nonempty (H.graph ≃g crossPolytope))
  have existsBad : ∃ n, P n := ⟨G.n,G,rfl,five,dense,bad⟩
  obtain ⟨H,order,conn,count,failure⟩ := Nat.find_spec existsBad
  apply none H
  refine ⟨conn,count,fun m => failure (.inl m),fun e => failure (.inr e),?_⟩
  intro J smaller connected edges
  by_contra absent
  exact Nat.find_min existsBad (smaller.trans_eq order) ⟨J,rfl,connected,edges,absent⟩

/-- Degree-seven quotient certificates, independent of the aggregate C21 module. -/
theorem degreeSevenBranch : DegreeSevenBranch := by
  rintro G order conn triangles ⟨v,degree⟩
  obtain ⟨D,sub,card,host⟩ := degreeSevenQuotient G order conn v degree
  have coverage := coverage_of_checks CoverageCheck.tablesValid ProfileEncoding.mappingsValid
  obtain ⟨r,profile⟩ := coverage G v D degree (triangles v) sub card
  exact ((NineCases.verified r).trans profile).trans host

theorem extremal (rst : DegreeSix.FourTerminalBound) (targets : RootedTargets)
    (helpers : RootedHelpers) (reduction : DNR_Reduction) (extract : DNR_Extraction) :
    Extremal 7 := by
  apply extremal_of_structure (by decide) (by decide) _
    (BilightGlobal.structureAt_seven targets helpers extract reduction)
    (DegreeSix.degreeSixBound_of_fourTerminals rst) degreeSevenBranch
  intro H bad
  by_contra h
  exact bad.2.2.2 (SmallOrder.denseSmall H bad.1 (by omega) bad.2.2.1)

theorem exact_edges (sharp : Extremal 7) (h : Minimal G) : 4 * G.n = G.edges + 8 := by
  have := h.dense
  by_contra ne
  exact h.free (sharp G (by have := h.five.1; omega) (bilight_of_connected h.five le_rfl) (by omega))

/-- On seven vertices, twenty edges suffice even if the missing pair has
arbitrary labels. -/
theorem sevenDense (G : Graph) (orderSeven : G.n = 7) (e : 20 ≤ G.edges) : IsMinor k7minus G.graph := by
  classical
  obtain ⟨n,H⟩ := G
  change n = 7 at orderSeven
  subst n
  change 20 ≤ H.edgeFinset.card at e
  change IsMinor k7minus H
  let top := (⊤ : SimpleGraph (Fin 7)).edgeFinset
  let F := top \ H.edgeFinset
  have cap : top.card = 21 := by decide
  have add : F.card + H.edgeFinset.card = top.card :=
    Finset.card_sdiff_add_card_eq_card (SimpleGraph.edgeFinset_mono le_top)
  have present {u v : Fin 7} (ne : u ≠ v) (no : ¬ H.Adj u v) : s(u,v) ∈ F :=
    Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ne,fun h => no (SimpleGraph.mem_edgeFinset.mp h)⟩
  by_cases complete : ∀ i j, i ≠ j → H.Adj i j
  · exact ⟨Model.ofInjectiveHom id Function.injective_id (fun {i j} h => complete i j h.1)⟩
  push_neg at complete
  obtain ⟨a,b,ab,miss⟩ := complete
  have eqF : F = {s(a,b)} := (Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (present ab miss)) (by simp; omega)).symm
  let s := Equiv.swap (0 : Fin 7) a
  let f := s.trans (Equiv.swap (s 1) b)
  have s0 : s 0 = a := Equiv.swap_apply_left _ _
  have diff : a ≠ s 1 := fun h => (by decide : (0 : Fin 7) ≠ 1) (s.injective (s0.trans h))
  have f0 : f 0 = a := by
    change Equiv.swap (s 1) b (s 0) = a
    rw [s0,Equiv.swap_apply_of_ne_of_ne diff ab]
  have f1 : f 1 = b := Equiv.swap_apply_left _ _
  refine ⟨Model.ofInjectiveHom f f.injective ?_⟩
  intro i j ij
  by_contra no
  have mem := present (f.injective.ne ij.1) no
  rw [eqF,Finset.mem_singleton] at mem
  rcases Sym2.eq_iff.mp mem with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact ij.2 (.inl ⟨f.injective (ha.trans f0.symm),f.injective (hb.trans f1.symm)⟩)
  · exact ij.2 (.inr ⟨f.injective (hb.trans f1.symm),f.injective (ha.trans f0.symm)⟩)

theorem order (h : Minimal G) : 9 ≤ G.n := by
  classical
  obtain ⟨n,H⟩ := G
  have lo : 5 < n := h.five.1
  have dense : 4 * n ≤ H.edgeFinset.card + 8 := h.dense
  have upper := H.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at upper
  by_contra small
  have cases : n = 6 ∨ n = 7 ∨ n = 8 := by change ¬9 ≤ n at small; omega
  rcases cases with rfl|rfl|rfl
  · have cap : H.edgeFinset.card ≤ 15 := upper
    omega
  · exact h.free (sevenDense _ rfl (by change 20 ≤ H.edgeFinset.card; omega))
  · exact (SmallOrder.fiveConnectedEight H h.five (by omega)).elim h.free h.exception

theorem notBilight (sharp : Extremal 7) (h : Minimal G) {x y : Fin G.n}
    (edge : G.graph.Adj x y) (few : G.trianglesOn x y ≤ 2) : ¬ (edgeContraction edge).Bilight := by
  obtain ⟨H,rfl,ord,minor,four,count,_⟩ := contractEdgeWithCutLift edge h.five
  intro bilight
  have den := h.dense
  exact h.free ((sharp _ (by have := four.1; omega) bilight (by omega)).trans minor)

/-- Both sides of the lifted dense bifragment retain the two contracted ends
in their boundaries. The first is low and contains no common neighbour. -/
theorem highGain (sharp : Extremal 7) (h : Minimal G) (noHeavy : NoSeparatedHeavy G)
    {x y : Fin G.n} (edge : G.graph.Adj x y) (few : G.trianglesOn x y ≤ 2) :
    ∃ U V : Finset (Fin G.n), 2 ≤ U.card ∧ 2 ≤ V.card ∧ G.Separated U V ∧
      (G.boundary U).card = 5 ∧ x ∈ G.boundary U ∧ y ∈ G.boundary U ∧
      (G.boundary V).card = 5 ∧ x ∈ G.boundary V ∧ y ∈ G.boundary V ∧
      density G U = 1 ∧ 1 ≤ density G V ∧
      (∀ w ∈ U, G.graph.Adj x w → ¬G.graph.Adj y w) ∧
      (density G V ≤ 1 → ∀ w ∈ V, G.graph.Adj x w → ¬G.graph.Adj y w) := by
  classical
  obtain ⟨H,pre,rfl,_,_,_,_,lift⟩ := contractEdgeWithShoreLift edge h.five
  have notLight := notBilight sharp h edge few
  unfold Bilight IsBilight at notLight
  push_neg at notLight
  obtain ⟨A,B,ha,hb,sep,smallA,smallB,posA,posB,_⟩ := notLight
  let J := edgeContraction edge
  have swap {H : Graph} {U V : Finset (Fin H.n)} (s : H.Separated U V) : H.Separated V U :=
    ⟨s.1.symm,fun _ hu _ hv e => s.2 _ hv _ hu e.symm⟩
  have collect (S T : Finset (Fin J.n)) (hs : S.Nonempty) (ht : T.Nonempty)
      (s : J.Separated S T) (ss : (J.boundary S).card ≤ 4) (sp : 4*S.card < J.incident S) :
      2 ≤ (pre S).card ∧ G.Separated (pre S) (pre T) ∧ (G.boundary (pre S)).card = 5 ∧
      x ∈ G.boundary (pre S) ∧ y ∈ G.boundary (pre S) ∧ 1 ≤ density G (pre S) ∧
      (density G (pre S) ≤ 1 → ∀ w ∈ pre S, G.graph.Adj x w → ¬G.graph.Adj y w) := by
    obtain ⟨cs,_,apart,bound,hx,hy,inc,strict⟩ := lift S T hs ht s ss
    change 4*S.card < (edgeContraction edge).incident S at sp
    refine ⟨cs ▸ LocalRooted.two_of_positive S hs ss sp,apart,bound,hx,hy,?_,?_⟩
    · unfold density
      rw [cs]
      omega
    · intro low w hw xw yw
      have better := strict w hw xw yw
      unfold density at low
      rw [cs] at low
      omega
  obtain ⟨sa,ab,ba,xa,ya,da,na⟩ := collect A B ha hb sep smallA posA
  obtain ⟨sb,ba',bb,xb,yb,db,nb⟩ := collect B A hb ha (swap sep) smallB posB
  by_cases lo : density G (pre A) ≤ 1
  · exact ⟨pre A,pre B,sa,sb,ab,ba,xa,ya,bb,xb,yb,by omega,db,na lo,nb⟩
  have lo' : density G (pre B) ≤ 1 := by
    by_contra high
    have nea : (pre A).Nonempty := Finset.card_pos.mp (by omega)
    have neb : (pre B).Nonempty := Finset.card_pos.mp (by omega)
    exact noHeavy (pre A) (pre B) ⟨nea,ba,pre B,neb,ab⟩ ⟨neb,bb,pre A,nea,ba'⟩ ab (by omega) (by omega)
  exact ⟨pre B,pre A,sb,sa,ba',bb,xb,yb,ba,xa,ya,by omega,da,nb lo',na⟩

end C21.Graph.FiveConn
