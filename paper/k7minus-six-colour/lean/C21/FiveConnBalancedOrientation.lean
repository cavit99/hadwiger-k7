import C21.FiveConnBalancedReplace
import C21.FiveConnCutSmall

/-! Closing both balanced alternatives in the five-cut orientation lemma. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd BilightGlobal

variable {G : Graph}

private theorem otherPair (P : FiveCut G) (size : 2 ≤ missing G P.roots) (i j : Fin 5) :
    ∃ k l, k ≠ l ∧ ¬G.graph.Adj (P.roots k) (P.roots l) ∧ s(k,l) ≠ s(i,j) := by
  classical
  let F := (rootGraph G P.roots)ᶜ
  have card : edgeCount F = F.edgeFinset.card := by
    rw [edgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
  have n : 2 ≤ F.edgeFinset.card := card ▸ size
  have nosub : ¬ F.edgeFinset ⊆ {s(i,j)} := by
    intro sub
    have := Finset.card_le_card sub
    rw [Finset.card_singleton] at this
    omega
  obtain ⟨e,he,diff⟩ := Finset.not_subset.mp nosub
  induction e using Sym2.inductionOn with
  | _ k l =>
    have edge : F.Adj k l := SimpleGraph.mem_edgeFinset.mp he
    exact ⟨k,l,edge.1,edge.2,by simpa using diff⟩

private theorem switchReplacement (P : FiveCut G) (b : Bool) {i j k l : Fin 5}
    (iso : (replacement P b i j).graph ≃g crossPolytope)
    (ij : i ≠ j) (non : ¬G.graph.Adj (P.roots i) (P.roots j))
    (kl : k ≠ l) (other : s(k,l) ≠ s(i,j)) : IsMinor k7minus (replacement P b k l).graph := by
  classical
  let U := (P.openSide (!b))ᶜ
  let f := retainedLabel P b
  have root (v : Fin 5) : P.roots v ∈ rootSet P.roots := (mem_roots _ _).mpr ⟨v,rfl⟩
  have ret (v : Fin 5) : P.roots v ∈ U := Finset.mem_compl.mpr (fun h =>
    Finset.disjoint_left.mp (cutSide P (!b)).disjoint h (root v))
  let a (v : Fin 5) := (label U).symm ⟨P.roots v,ret v⟩
  have fa (v : Fin 5) : f (a v) = P.roots v :=
    congrArg Subtype.val ((label U).apply_symm_apply _)
  have distinct : s(P.roots k,P.roots l) ≠ s(P.roots i,P.roots j) :=
    by
      intro eq
      apply other
      apply Sym2.map.injective P.roots.injective
      exact eq
  have old : (replacement P b i j).graph.Adj (a k) (a l) := by
    apply (replacement_adj P b i j _ _).mpr
    right; change f (a k) ∈ _ ∧ f (a l) ∈ _ ∧ f (a k) ≠ f (a l) ∧ s(f (a k),f (a l)) ≠ _
    rw [fa,fa]; exact ⟨root _,root _,P.roots.injective.ne kl,distinct⟩
  have add : (replacement P b k l).graph.Adj (a i) (a j) := by
    apply (replacement_adj P b k l _ _).mpr
    right; change f (a i) ∈ _ ∧ f (a j) ∈ _ ∧ f (a i) ≠ f (a j) ∧ s(f (a i),f (a j)) ≠ _
    rw [fa,fa]; exact ⟨root _,root _,P.roots.injective.ne ij,Ne.symm distinct⟩
  have ne : a i ≠ a j := fun e => ij (P.roots.injective ((fa _).symm.trans ((congrArg f e).trans (fa _))))
  have no : ¬(replacement P b i j).graph.Adj (a i) (a j) := by
    intro e
    rcases (replacement_adj P b i j _ _).mp e with h | h
    · exact non (by change G.graph.Adj (f (a i)) (f (a j)) at h; simpa only [fa] using h)
    · exact h.2.2.2 (by change s(f (a i),f (a j)) = _; rw [fa,fa])
  apply octahedronSwitch (K := replacement P b k l) iso (Function.Embedding.refl _) old ne no _ add
  intro u v e diff
  apply (replacement_adj P b k l _ _).mpr
  rcases (replacement_adj P b i j _ _).mp e with h | ⟨hu,hv,uv,_⟩
  · exact .inl h
  · refine .inr ⟨hu,hv,uv,?_⟩
    intro eq
    apply diff
    apply Sym2.map.injective f.injective
    change s(f u,f v) = s(f (a k),f (a l))
    rwa [fa,fa]

/-- Lemma 7.2. A proper five-cut of a minimum counterexample has one
low shore; the other supplies at least one more unit of density than the
number of missing pairs on the boundary. -/
theorem orientationEquality (sharp : Extremal 7) (h : Minimal G) (targets : RootedTargets)
    (helpers : RootedHelpers) (P : FiveCut G) (proper : ∀ b, (P.openSide b).Nonempty) :
    Oriented P := by
  classical
  have eqn : globalDensity G = -8 := by
    have := exact_edges sharp h; unfold globalDensity; omega
  rcases orientationOrBalanced h.five h.free eqn targets helpers P proper with done | ⟨eq,bc⟩
  · exact done
  exfalso
  have both (b : Bool) : BalancedCase P (density G (P.openSide b)) := by
    cases b
    · exact bc
    · exact eq ▸ bc
  obtain ⟨b,x,hx,y,hy,xy,no,route⟩ := balancedRoute P bc h.five proper
  obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hx
  obtain ⟨j,rfl⟩ := (mem_roots _ _).mp hy
  have ij : i ≠ j := fun e => xy (congrArg _ e)
  have light := cut_light_of_five_connected P h.five (!b) (proper _)
  have minor {k l : Fin 5} (ne : k ≠ l) (non : ¬G.graph.Adj (P.roots k) (P.roots l)) :
      (replacement P b k l).Minor G := by
    obtain ⟨M⟩ := balancedModel targets P (!b) light (both _) ne non
    exact replacement_minor P b M
  let J := replacement P b i j
  have Jminor : J.Minor G := minor ij no
  have Jfive := replacement_five P b h.five proper ij route
  have count := replacement_count P b ij no
  have order := replacement_order P b i j
  have den : 3 ≤ density G (P.openSide b) := by rcases both b with z|z <;> omega
  have enough : 4 * J.n ≤ J.edges + 8 := by
    unfold density at den; change 4 * (replacement P b i j).n ≤ (replacement P b i j).edges + 8
    omega
  have less : J.n < G.n := by
    have := vertex_count P b; have := Finset.card_pos.mpr (proper (!b))
    change (replacement P b i j).n < G.n; omega
  obtain ⟨iso⟩ := (h.smaller J less Jfive enough).resolve_left (fun m => h.free (m.trans Jminor))
  obtain ⟨k,l,kl,missingKL,diff⟩ := otherPair P (by rcases bc with z|z <;> omega) i j
  exact h.free ((switchReplacement P b iso ij no kl diff).trans (minor kl missingKL))

end C21.Graph.FiveConn
