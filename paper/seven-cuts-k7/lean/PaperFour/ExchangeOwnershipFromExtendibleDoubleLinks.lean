import PaperFour.CutExchangeDecode
import PaperFour.ExchangeTripleLinkCloseCriticalSix
import PaperFour.ExchangeOwnersFromSideLinkages

namespace PaperFour.ExchangeOwnershipFromExtendibleDoubleLinks
open C21 C21.Graph Finset
open scoped Classical
private theorem exchange_nodup_ofFn {α : Type*} {n : ℕ} (f : Fin n → α)
    (hf : Function.Injective f) : (List.ofFn f).Nodup := by
  first
  | exact List.nodup_ofFn.mpr hf
  | exact List.nodup_ofFn hf
  | induction n with
    | zero => simp
    | succ n ih =>
        rw [List.ofFn_succ, List.nodup_cons]
        constructor
        · intro h
          obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
          have he : f i.succ = f 0 := by
            first | exact hi | exact hi.symm
          have hv := congrArg Fin.val (hf he)
          change i.val + 1 = 0 at hv
          omega
        · apply ih
          intro i j h
          apply Fin.ext
          have hv := congrArg Fin.val (hf h)
          change i.val + 1 = j.val + 1 at hv
          omega

theorem exchange_ownership_from_extendible_double_links : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (w : List (List (Fin 7 × Fin 7))), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → T.card = 7 → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ U ∈ [A,B], (∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) ∧ (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → w ≠ [] → (w.zip w.tail).all (fun p => (p.1.filter (fun e => p.2.contains e)).length == 2) = true → w.all (fun x => decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) && x.all (fun e => E.contains e)) = true → E.all (fun q => E.all (fun e => E.all (fun p => !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup || w.any (fun x => x.contains q && x.contains e && x.contains p)))) = true → let Pair := Fin 7 × Fin 7; let S := (w.map List.toFinset).toFinset; let linked := fun (U : Finset (Fin G.n)) (m : Finset Pair) => ∃ L : Pair → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); let owns := fun (U : Finset (Fin G.n)) (m : Finset Pair) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ m ∈ S, ∀ q ⊆ m, q.card = 2 → linked A q ∧ linked B q) → (∀ m ∈ S, ¬ linked A m ∧ ¬ linked B m) ∧ (∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ m ∈ S, owns X m) ∧ (∀ q : Finset Pair, q.card = 2 → (∃ m ∈ S, q ⊆ m) → owns Y q ∧ ¬ owns X q)) := by
  intro G A B T t E w hcrit hAB hT hcard ht htT hside hind hE hw hzip hentries hcover
  intro Pair S linked owns hdoubles
  obtain ⟨_, hdecode, _⟩ :=
    PaperFour.CutExchangeDecode.cut_exchange_decode G t E w hE hw hzip hentries hcover
  have hBA : G.Separated B A := by
    obtain ⟨hd, ha⟩ := hAB
    refine ⟨hd.symm, ?_⟩
    intro b hb a ha' hab
    exact ha a ha' b hb hab.symm
  have hT' (x : Fin G.n) : x ∈ T ↔ x ∉ B ∧ x ∉ A :=
    (hT x).trans and_comm
  have hno (m : Finset Pair) (hm : m ∈ S) : ¬ linked A m ∧ ¬ linked B m := by
    obtain ⟨hmcard, hedge, hdisj⟩ := (hdecode m).mp hm
    have hsize : Fintype.card ↥m = 3 := by
      simpa only [Fintype.card_coe] using hmcard
    let en : Fin 3 ≃ ↥m := (Fintype.equivFinOfCardEq hsize).symm
    let e : Fin 3 → Pair := fun i => (en i).val
    have he (i : Fin 3) : e i ∈ m := (en i).property
    have heinj : Function.Injective e := by
      intro i j hij
      exact en.injective (Subtype.ext hij)
    let p : Fin 3 → Fin G.n := fun i => t (e i).1
    let q : Fin 3 → Fin G.n := fun i => t (e i).2
    have hcross (i j : Fin 3) (hij : i ≠ j) {v : Fin 7}
        (hi : v ∈ ({(e i).1, (e i).2} : Finset (Fin 7)))
        (hj : v ∈ ({(e j).1, (e j).2} : Finset (Fin 7))) : False :=
      Finset.disjoint_left.mp
        (hdisj (e i) (he i) (e j) (he j) (fun h => hij (heinj h))) hi hj
    have hp : Function.Injective p := by
      intro i j h
      by_contra hij
      have hv : (e i).1 = (e j).1 := ht h
      exact hcross i j hij (v := (e i).1) (by simp) (by simp [hv])
    have hq : Function.Injective q := by
      intro i j h
      by_contra hij
      have hv : (e i).2 = (e j).2 := ht h
      exact hcross i j hij (v := (e i).2) (by simp) (by simp [hv])
    have hpq (i j : Fin 3) : p i ≠ q j := by
      intro h
      have hv : (e i).1 = (e j).2 := ht h
      by_cases hij : i = j
      · rw [← hij] at hv
        exact (ne_of_lt (hedge (e i) (he i)).1) hv
      · exact hcross i j hij (v := (e i).1) (by simp) (by simp [hv])
    have hnodup : (List.ofFn p ++ List.ofFn q).Nodup := by
      change List.Pairwise (fun a b => a ≠ b) (List.ofFn p ++ List.ofFn q)
      rw [List.pairwise_append]
      refine ⟨exchange_nodup_ofFn p hp, exchange_nodup_ofFn q hq, ?_⟩
      intro a ha b hb hab
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hb
      exact hpq i j (by grind)
    have hterm (i : Fin 3) : p i ∈ T ∧ q i ∈ T ∧ ¬ G.graph.Adj (p i) (q i) :=
      ⟨(htT (p i)).2 ⟨(e i).1, rfl⟩, (htT (q i)).2 ⟨(e i).2, rfl⟩,
        (hedge (e i) (he i)).2⟩
    have exclude (U V : Finset (Fin G.n)) (hUV : G.Separated U V)
        (hpart : ∀ x, x ∈ T ↔ x ∉ U ∧ x ∉ V) (hU : U ∈ [A, B])
        (hdV : ∀ r ⊆ m, r.card = 2 → linked V r) : ¬ linked U m := by
      rintro ⟨K, hK, hKd⟩
      refine PaperFour.ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
        G U V T p q hcrit hUV hpart hcard (hside U hU).1 (hside U hU).2
        hind hnodup hterm ?_ ?_
      · intro i j hij
        have hne : e i ≠ e j := fun h => hij (heinj h)
        let r : Finset Pair := {e i, e j}
        have hri : e i ∈ r := by simp [r]
        have hrj : e j ∈ r := by simp [r]
        have hrs : r ⊆ m := by
          intro z hz
          have hz' : z = e i ∨ z = e j := by simpa [r] using hz
          rcases hz' with hi | hj
          · rw [hi]
            exact he i
          · rw [hj]
            exact he j
        have hrc : r.card = 2 := Finset.card_pair hne
        obtain ⟨L, hL, hLd⟩ := hdV r hrs hrc
        exact ⟨L (e i), L (e j), hL (e i) hri, hL (e j) hrj,
          hLd (e i) hri (e j) hrj hne⟩
      · exact ⟨fun i => K (e i), fun i => hK (e i) (he i),
          fun i j hij => hKd (e i) (he i) (e j) (he j) (fun h => hij (heinj h))⟩
    exact ⟨exclude A B hAB hT (by simp) (fun r hrs hrc => (hdoubles m hm r hrs hrc).2),
      exclude B A hBA hT' (by simp) (fun r hrs hrc => (hdoubles m hm r hrs hrc).1)⟩
  exact ⟨hno,
    PaperFour.ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
      G A B T t E w hcrit hAB hT ht htT hind hE hw hzip hentries hcover hdoubles hno⟩

end PaperFour.ExchangeOwnershipFromExtendibleDoubleLinks

#print axioms PaperFour.ExchangeOwnershipFromExtendibleDoubleLinks.exchange_ownership_from_extendible_double_links
