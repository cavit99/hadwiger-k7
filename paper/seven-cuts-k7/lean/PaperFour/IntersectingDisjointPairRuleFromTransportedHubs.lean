import PaperFour.IntersectingRootedUseProfiles
import PaperFour.IsolatedCoarsePairExactFromDesignatedSplit
import PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
import PaperFour.RetainedColourFromOwnedCutPartition

namespace PaperFour.IntersectingDisjointPairRuleFromTransportedHubs
open C21 C21.Graph Finset
open scoped Classical
theorem intersecting_disjoint_pair_rule_from_transported_hubs : ∀ (G : Graph) (T A B H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)) (r a b c d : Fin G.n), let X : Finset (Fin G.n) := {r,a,b}; let Y : Finset (Fin G.n) := {r,c,d}; let stable := fun (I : Finset (Fin G.n)) => G.graph.IsIndepSet (↑I : Set (Fin G.n)); let conn := fun (I : Finset (Fin G.n)) => ∀ x y : Fin G.n, x ∈ I → y ∈ I → Within G.graph (fun (w : Fin G.n) => w ∈ I) x y; let hit := fun (I J : Finset (Fin G.n)) => ∃ x y : Fin G.n, x ∈ I ∧ y ∈ J ∧ G.graph.Adj x y; let own := fun (I J : Finset (Fin G.n)) => ∃ f : Fin G.n → Fin 6, (∀ x y : Fin G.n, x ∈ A ∪ T → y ∈ A ∪ T → G.graph.Adj x y → f x ≠ f y) ∧ ∀ x y : Fin G.n, x ∈ T → y ∈ T → (f x = f y ↔ x = y ∨ (x ∈ I ∧ y ∈ I) ∨ (x ∈ J ∧ y ∈ J)); SevenColour.CriticalAt 6 G → KConnected 7 G → A.Nonempty → B.Nonempty → G.Separated A B → (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) → T.card = 7 → [r,a,b,c,d].Nodup → ({r,a,b,c,d} : Finset (Fin G.n)) ⊆ T → stable X → stable Y → (∀ I : Finset (Fin G.n), I ⊆ T → stable I → I.card ≤ 3) → (∀ I J : Finset (Fin G.n), I ⊆ T → J ⊆ T → I.card = 3 → J.card = 3 → stable I → stable J → ¬ Disjoint I J) → H ⊆ B → L ⊆ B → Disjoint H L → conn H → conn L → hit H L → (∀ x : Fin G.n, x ∈ T → x ∈ M x ∧ M x ⊆ insert x B ∧ conn (M x) ∧ Disjoint (M x) H ∧ Disjoint (M x) L ∧ (hit (M x) H ∨ hit (M x) L)) → (∀ x y : Fin G.n, x ∈ T → y ∈ T → x ≠ y → Disjoint (M x) (M y)) → (∀ x : Fin G.n, x ∈ ({a,b,c} : Finset (Fin G.n)) → hit (M x) H ∧ hit (M x) L) → own X {c,d} ∨ own Y {a,b} := by
  classical
  intro G T A B H L M r a b c d X Y stable conn hit own
  intro hcrit hk hA hB hsep hT hcard hnd hsub hX hY hsmall hinter
    hHB hLB hHL hconnH hconnL hhit hM hMM hpin
  let F : Finset (Fin G.n) := {r,a,b,c,d}
  let D : Finset (Fin G.n) := {a,b,c}
  change F ⊆ T at hsub
  have hne : r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ≠ d ∧ a ≠ b ∧ a ≠ c ∧
      a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
  obtain ⟨hra, hrb, hrc, hrd, hab, hac, had, hbc, hbd, hcd⟩ := hne
  have hF : F.card = 5 := by
    simp [F, Finset.card_insert_of_notMem, hra, hrb, hrc, hrd,
      hab, hac, had, hbc, hbd, hcd]
  have hrest : (T \ F).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard, hF]
  obtain ⟨z, t, hzt, hrest_eq⟩ := Finset.card_eq_two.mp hrest
  let Q : Finset (Fin G.n) := {z,t}
  change T \ F = Q at hrest_eq
  have hQc : Q.card = 2 := hrest_eq ▸ hrest
  have hTF : T = F ∪ Q := by
    ext x
    rw [← hrest_eq]
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ F
    · simp [hx, hsub hx]
    · simp [hx]
  have hFQ : Disjoint F Q := by
    rw [← hrest_eq]
    exact Finset.disjoint_left.mpr
      (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
  have hDF : D ⊆ F := by
    intro x hx
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton]
    rcases hx with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
  have hit' (I J : Finset (Fin G.n)) :
      hit I J ↔ ∃ x ∈ I, ∃ y ∈ J, G.graph.Adj x y := by
    constructor
    · rintro ⟨x, y, hx, hy, e⟩
      exact ⟨x, hx, y, hy, e⟩
    · rintro ⟨x, hx, y, hy, e⟩
      exact ⟨x, y, hx, hy, e⟩
  obtain ⟨u, hu, v, hv, _⟩ := (hit' H L).mp hhit
  obtain ⟨tag, hprofile⟩ :=
    IntersectingRootedUseProfiles.intersecting_rooted_use_profiles
      G A B T D H L M hcrit hsep hT (hDF.trans hsub) ⟨u, hu⟩ ⟨v, hv⟩
      hHB hLB hHL (fun x hx y hy => hconnH x y hx hy)
      (fun x hx y hy => hconnL x y hx hy) ((hit' H L).mp hhit)
      (by
        intro x hx
        obtain ⟨hr, hs, hc, hh, hl, hhits⟩ := hM x hx
        refine ⟨hr, hs, (fun y hy w hw => hc y w hy hw), hh, hl, ?_⟩
        exact hhits.imp (hit' (M x) H).mp (hit' (M x) L).mp)
      (by
        intro x hx
        exact ⟨(hit' (M x) H).mp (hpin x hx).1, (hit' (M x) L).mp (hpin x hx).2⟩)
      (fun x hx y hy hxy => hMM x y hx hy hxy) hsmall
      (fun I hI J hJ hIc hJc hIs hJs => hinter I J hI hJ hIc hJc hIs hJs)
  have solve (U : Finset (Fin G.n)) (p q : Fin G.n) (hpq : p ≠ q)
      (hUP : F = U ∪ {p,q}) (hUc : U.card = 3)
      (hd : Disjoint U {p,q}) (hUs : stable U) (hPs : stable {p,q})
      (htags : ∃ e : Bool, (∀ x ∈ U \ D, tag x = e) ∧
        ∀ x ∈ ({p,q} : Finset (Fin G.n)) \ D, tag x = !e) :
      own U {p,q} := by
    let P : Finset (Fin G.n) := {p,q}
    let W : Finset (Fin G.n) := {p,q,z,t}
    change F = U ∪ P at hUP
    change Disjoint U P at hd
    have hUF : U ⊆ F := by
      rw [hUP]
      exact fun _ hx => Finset.mem_union.mpr (Or.inl hx)
    have hPF : P ⊆ F := by
      rw [hUP]
      exact fun _ hx => Finset.mem_union.mpr (Or.inr hx)
    have hUT : U ⊆ T := hUF.trans hsub
    have hPT : P ⊆ T := hPF.trans hsub
    have hPQ : Disjoint P Q := hFQ.mono_left hPF
    have hUdisj : Disjoint U (P ∪ Q) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hm
      rcases Finset.mem_union.mp hm with hp | hq
      · exact (Finset.disjoint_left.mp hd) hx hp
      · exact (Finset.disjoint_left.mp hFQ) (hUF hx) hq
    have hsplit : T = U ∪ P ∪ Q := by rw [hTF, hUP]
    have hPc : P.card = 2 := by simp [P, Finset.card_insert_of_notMem, hpq]
    have hp : p ∈ P := by simp [P]
    have hq : q ∈ P := by simp [P]
    obtain ⟨f, hf, hfU, hfP⟩ :
        ∃ f : Fin G.n → Fin 6,
          (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
          (∀ x ∈ U, ∀ y ∈ U, f x = f y) ∧ f p = f q := by
      rcases hprofile U P Q hsplit hUc hPc hQc hUdisj hPQ hUs hPs htags with
        h | ⟨_, h⟩
      all_goals
        obtain ⟨f, hf, he⟩ := h
        refine ⟨f, hf, ?_, ?_⟩
        · intro x hx y hy
          by_cases hxy : x = y
          · rw [hxy]
          · exact (he x (hUT hx) y (hUT hy) hxy).mpr ⟨U, by simp, hx, hy⟩
        · exact (he p (hPT hp) q (hPT hq) hpq).mpr ⟨P, by simp, hp, hq⟩
    have hW : P ∪ Q = W := by
      ext x
      simp only [Finset.mem_union, P, Q, W, Finset.mem_insert, Finset.mem_singleton,
        or_assoc]
    have hTU : T = U ∪ W := by
      simpa only [Finset.union_assoc, hW] using hsplit
    have hUW : Disjoint U W := hW ▸ hUdisj
    have hWT : W ⊆ T := by
      rw [hTU]
      exact fun _ hx => Finset.mem_union.mpr (Or.inr hx)
    have hno (I : Finset (Fin G.n)) (hIW : I ⊆ W) (hIc : I.card = 3) :
        ¬ stable I := by
      intro hIs
      exact hinter U I hUT (hIW.trans hWT) hUc hIc hUs hIs (hUW.mono_right hIW)
    have cross (x y : Fin G.n) (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y := by
      intro e
      exact (Finset.disjoint_left.mp hPQ) hx (e.symm ▸ hy)
    have hz : z ∈ Q := by simp [Q]
    have ht : t ∈ Q := by simp [Q]
    have hndW : [p,q,z,t].Nodup := by
      simp [List.nodup_cons, hpq, cross p z hp hz, cross p t hp ht,
        cross q z hq hz, cross q t hq ht, hzt]
    obtain ⟨g, hg, heq⟩ :=
      IsolatedCoarsePairExactFromDesignatedSplit.isolated_coarse_pair_exact_from_designated_split
        G (A ∪ T) T U p q z t f hndW
        (fun _ hx => Finset.mem_union.mpr (Or.inr hx)) hTU hUW hUc hsmall hno
        hf hfU hfP
        (fun g hg hgU hgp hgq hgz hgt _ _ =>
          IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
            G T A B U p q z t g hcrit hk hsep hT hA hB hndW hTU hUW hUc
            hsmall hno hg hgU hgp hgq hgz hgt)
    exact ⟨g, fun x y hx hy => hg x hx y hy, fun x y hx hy => heq x hx y hy⟩
  have stable_sub (I J : Finset (Fin G.n)) (hIJ : I ⊆ J) (hJ : stable J) :
      stable I := by
    have hs : (↑I : Set (Fin G.n)) ⊆ (↑J : Set (Fin G.n)) := by
      intro x hx
      exact hIJ hx
    change G.graph.IsIndepSet (↑J : Set (Fin G.n)) at hJ
    first
    | exact hJ.mono hs
    | exact fun _ hx _ hy hxy => hJ (hs hx) (hs hy) hxy
  by_cases he : tag r = tag d
  · right
    refine solve Y a b hab ?_ ?_ ?_ hY (stable_sub {a,b} X ?_ hX) ?_
    · ext x
      simp only [F, Y, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        or_assoc, or_left_comm, or_comm]
    · simp [Y, Finset.card_insert_of_notMem, hrc, hrd, hcd]
    · refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with e | e | e <;> rw [e] at hy <;>
        simp [hra, hrb, hac.symm, hbc.symm, had.symm, hbd.symm] at hy
    · intro x hx
      exact Finset.mem_insert.mpr (Or.inr hx)
    · refine ⟨tag r, ?_, ?_⟩
      · intro x hx
        obtain ⟨hxY, hxD⟩ := Finset.mem_sdiff.mp hx
        have hxc : x ≠ c := fun e => hxD (by simp [D, e])
        simp [Y, hxc] at hxY
        rcases hxY with e | e
        · rw [e]
        · rw [e, he]
      · intro x hx
        obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
        exfalso
        apply hxD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxP
        simp only [D, Finset.mem_insert, Finset.mem_singleton]
        exact hxP.imp id Or.inl
  · left
    refine solve X c d hcd ?_ ?_ ?_ hX (stable_sub {c,d} Y ?_ hY) ?_
    · ext x
      simp only [F, X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        or_assoc]
    · simp [X, Finset.card_insert_of_notMem, hra, hrb, hab]
    · refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with e | e | e <;> rw [e] at hy <;>
        simp [hrc, hrd, hac, had, hbc, hbd] at hy
    · intro x hx
      exact Finset.mem_insert.mpr (Or.inr hx)
    · refine ⟨tag r, ?_, ?_⟩
      · intro x hx
        obtain ⟨hxX, hxD⟩ := Finset.mem_sdiff.mp hx
        have hxa : x ≠ a := fun e => hxD (by simp [D, e])
        have hxb : x ≠ b := fun e => hxD (by simp [D, e])
        have e : x = r := by simpa [X, hxa, hxb] using hxX
        rw [e]
      · intro x hx
        obtain ⟨hxP, hxD⟩ := Finset.mem_sdiff.mp hx
        have hxc : x ≠ c := fun e => hxD (by simp [D, e])
        have e : x = d := by simpa [hxc] using hxP
        rw [e]
        cases hr : tag r <;> cases htd : tag d <;> simp [hr, htd] at he ⊢

end PaperFour.IntersectingDisjointPairRuleFromTransportedHubs

#print axioms PaperFour.IntersectingDisjointPairRuleFromTransportedHubs.intersecting_disjoint_pair_rule_from_transported_hubs
