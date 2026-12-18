import PaperFour.TransferDistinctArmContacts
import PaperFour.TransferSharedArmRim

namespace PaperFour.TransferCompleteArmOwnership
open C21 C21.Graph Finset
open scoped Classical
theorem transfer_complete_arm_ownership : ∀ (G : Graph) (T A R Kc V₀ : Finset (Fin G.n)) (p q z t u v c h : Fin G.n) (l : G.graph.Walk z t) (f : Fin G.n → Fin 6), let D := A ∪ T; let L := l.support.toFinset; let conn := fun (S : Finset (Fin G.n)) => ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b; let touch := fun (S S' : Finset (Fin G.n)) => ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b; [p,q,z,t,u,v,c].Nodup → T = {p,q,z,t,u,v,c} → h ∈ ({u,v} : Finset (Fin G.n)) → l.IsPath → R ∪ Kc ⊆ D → R ∩ T = {p,q} → Kc ∩ T = {c} → L ∩ T = {z,t} → L ⊆ D \ (R ∪ Kc) → V₀ ⊆ D \ (R ∪ Kc ∪ L) → V₀ ∩ T = {v} → v ∈ V₀ → conn V₀ → (∀ a ∈ V₀, f a = 1 ∨ f a = f v) → f z = 2 → f t = 3 → (∀ a ∈ L, f a = 2 ∨ f a = 3) → (if h = u then f u = 0 ∧ f v = 5 else f v = 0 ∧ f u = 5) → Within G.graph (fun a => a ∈ D \ (R ∪ Kc) ∧ (f a = 2 ∨ f a = 0)) z h → Within G.graph (fun a => a ∈ D \ (R ∪ Kc) ∧ (f a = 3 ∨ f a = f v)) t v → G.graph.Adj u t → (∀ a ∈ ({u,v,c} : Finset (Fin G.n)), a ≠ h → G.graph.Adj z a) → touch {z} {p,q} → touch {t} {p,q} → touch {u} {p,q} → Disjoint R Kc → ∃ X Y V : Finset (Fin G.n), X ∪ Y ∪ V ⊆ D ∧ V₀ ⊆ V ∧ X ∩ T = {z} ∧ Y ∩ T = {t} ∧ V ∩ T = {v} ∧ ([R,X,Y,{u},V,Kc] : List (Finset (Fin G.n))).Pairwise Disjoint ∧ conn X ∧ conn Y ∧ conn V ∧ touch R X ∧ touch R Y ∧ touch X Y ∧ touch {u} R ∧ touch {u} X ∧ touch {u} Y ∧ touch V X ∧ touch V Y ∧ touch Kc X := by
  classical
  intro G T A R Kc V₀ p q z t u v c h l f
  dsimp only
  intro hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hzt : z ≠ t := by tauto
  have hvc : v ≠ c := by tauto
  have hnu : u ≠ p ∧ u ≠ q ∧ u ≠ z ∧ u ≠ t ∧ u ≠ v ∧ u ≠ c := by
    refine ⟨Ne.symm ?_, Ne.symm ?_, Ne.symm ?_, Ne.symm ?_, ?_, ?_⟩ <;> tauto
  obtain ⟨hup, huq, huz, hut, huv, huc⟩ := hnu
  intro hT hh hl hRKD hRT hKT hLT hLE hVsub hVT hv₀ hconn₀ hpal₀
    hfz hft hpalL hcolors hzh htv hutEdge hzEdge hzR htR huR hRK
  let D := A ∪ T
  let L := l.support.toFinset
  let K := R ∪ Kc
  let E := D \ K
  let F := D \ (K ∪ {u})
  let conn := fun (S : Finset (Fin G.n)) =>
    ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b
  let touch := fun (S S' : Finset (Fin G.n)) =>
    ∃ a ∈ S, ∃ b ∈ S', G.graph.Adj a b
  have flip {S B : Finset (Fin G.n)} (hs : touch S B) : touch B S := by
    obtain ⟨a, ha, b, hb, e⟩ := hs
    exact ⟨b, hb, a, ha, e.symm⟩
  have liftTouch {S B S' B' : Finset (Fin G.n)}
      (hs : S ⊆ S') (hb : B ⊆ B') (he : touch S B) : touch S' B' := by
    obtain ⟨a, ha, b, hb', e⟩ := he
    exact ⟨a, hs ha, b, hb hb', e⟩
  have sing {a : Fin G.n} {S : Finset (Fin G.n)} (ha : a ∈ S) : {a} ⊆ S := by
    intro b hb
    rw [Finset.mem_singleton.mp hb]
    exact ha
  have hpR : p ∈ R :=
    (Finset.mem_inter.mp (show p ∈ R ∩ T by rw [hRT]; simp)).1
  have hqR : q ∈ R :=
    (Finset.mem_inter.mp (show q ∈ R ∩ T by rw [hRT]; simp)).1
  have hcK : c ∈ Kc :=
    (Finset.mem_inter.mp (show c ∈ Kc ∩ T by rw [hKT]; simp)).1
  have hpqR : ({p,q} : Finset (Fin G.n)) ⊆ R := by
    intro a ha
    rcases Finset.mem_insert.mp ha with e | ha
    · rw [e]
      exact hpR
    · rw [Finset.mem_singleton.mp ha]
      exact hqR
  have hzT : z ∈ T := by simp [hT]
  have htT : t ∈ T := by simp [hT]
  have huT : u ∈ T := by simp [hT]
  have hvT : v ∈ T := by simp [hT]
  have huNotR : u ∉ R := by
    intro ha
    have hm : u ∈ R ∩ T := Finset.mem_inter.mpr ⟨ha, huT⟩
    rw [hRT] at hm
    simp [hup, huq] at hm
  have huNotKc : u ∉ Kc := by
    intro ha
    have hm : u ∈ Kc ∩ T := Finset.mem_inter.mpr ⟨ha, huT⟩
    rw [hKT] at hm
    exact huc (Finset.mem_singleton.mp hm)
  have huNotL : u ∉ L := by
    intro ha
    have hm : u ∈ l.support.toFinset ∩ T := Finset.mem_inter.mpr ⟨ha, huT⟩
    rw [hLT] at hm
    simp [huz, hut] at hm
  have huNotV₀ : u ∉ V₀ := by
    intro ha
    have hm : u ∈ V₀ ∩ T := Finset.mem_inter.mpr ⟨ha, huT⟩
    rw [hVT] at hm
    exact huv (Finset.mem_singleton.mp hm)
  have huE : u ∈ E := by
    change u ∈ (A ∪ T) \ (R ∪ Kc)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr huT), ?_⟩
    exact fun ha => (Finset.mem_union.mp ha).elim huNotR huNotKc
  have hVEL : V₀ ⊆ E \ L := by
    intro a ha
    have hs := hVsub ha
    simp only [E, D, K, L, Finset.mem_sdiff, Finset.mem_union, not_or] at hs ⊢
    tauto
  have memF (a : Fin G.n) : a ∈ F ↔ a ∈ E ∧ a ≠ u := by
    simp only [F, E, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or] <;>
      tauto
  have hVF : V₀ ⊆ F := by
    intro a ha
    refine (memF a).mpr ⟨(Finset.mem_sdiff.mp (hVEL ha)).1, ?_⟩
    intro ea
    rw [ea] at ha
    exact huNotV₀ ha
  have packet : ∃ X Y V : Finset (Fin G.n),
      X ⊆ F ∧ Y ⊆ F ∧ V ⊆ F ∧ z ∈ X ∧ t ∈ Y ∧ V₀ ⊆ V ∧
      Disjoint X Y ∧ Disjoint X V ∧ Disjoint Y V ∧ conn X ∧ conn Y ∧ conn V ∧
      touch X Y ∧ touch {u} X ∧ touch V X ∧ touch V Y := by
    rcases (show h = u ∨ h = v by simpa only [Finset.mem_insert, Finset.mem_singleton] using hh)
      with he | he
    · rw [if_pos he] at hcolors
      obtain ⟨hfu, hfv⟩ := hcolors
      rw [he] at hzh
      have huEL : u ∈ E \ L := Finset.mem_sdiff.mpr ⟨huE, huNotL⟩
      have hVfor : V₀ ⊆ E \ insert u L := by
        intro a ha
        obtain ⟨haE, haL⟩ := Finset.mem_sdiff.mp (hVEL ha)
        refine Finset.mem_sdiff.mpr ⟨haE, ?_⟩
        intro hm
        rcases Finset.mem_insert.mp hm with ea | hm
        · rw [ea] at ha
          exact huNotV₀ ha
        · exact haL hm
      have hpal : ∀ a ∈ V₀, f a = 1 ∨ f a = 5 := by
        simpa only [hfv] using hpal₀
      have htv' : Within G.graph (fun a => a ∈ E ∧ (f a = 3 ∨ f a = 5)) t v := by
        simpa only [hfv] using htv
      obtain ⟨X, Y, hzX, htY, hXYsub, hXY, hconnX, hconnY, hXYe, hXu, hYV⟩ :=
        PaperFour.TransferDistinctArmContacts.transfer_distinct_arm_contacts
          G D K V₀ z t u v f l hl hLE huEL hVfor hv₀ hfz hft hfu hfv hpal hzh htv'
      have restrict {S : Finset (Fin G.n)} (hs : S ⊆ X ∪ Y) :
          S ⊆ F ∧ Disjoint S V₀ := by
        refine ⟨?_, Finset.disjoint_left.mpr ?_⟩
        · intro a ha
          obtain ⟨haE, haBad⟩ := Finset.mem_sdiff.mp (hXYsub (hs ha))
          exact (memF a).mpr ⟨haE, fun ea => haBad (Finset.mem_insert.mpr (Or.inl ea))⟩
        · intro a ha haV
          exact (Finset.mem_sdiff.mp (hXYsub (hs ha))).2
            (Finset.mem_insert.mpr (Or.inr haV))
      obtain ⟨hXF, hXV⟩ := restrict (S := X) (by
        intro a ha
        exact Finset.mem_union.mpr (Or.inl ha))
      obtain ⟨hYF, hYVd⟩ := restrict (S := Y) (by
        intro a ha
        exact Finset.mem_union.mpr (Or.inr ha))
      have hzv : G.graph.Adj z v :=
        hzEdge v (by simp) (by rw [he]; exact huv.symm)
      exact ⟨X, Y, V₀, hXF, hYF, hVF, hzX, htY, (by intro a ha; exact ha),
        hXY, hXV, hYVd, hconnX, hconnY, hconn₀, hXYe, flip hXu,
        ⟨v, hv₀, z, hzX, hzv.symm⟩, flip hYV⟩
    · have hne : h ≠ u := by rw [he]; exact huv.symm
      rw [if_neg hne] at hcolors
      obtain ⟨hfv, hfu⟩ := hcolors
      rw [he] at hzh
      rw [hfv] at htv
      have hLF : L ⊆ F := by
        intro a ha
        refine (memF a).mpr ⟨hLE ha, ?_⟩
        intro ea
        rw [ea] at ha
        exact huNotL ha
      have hVFL : V₀ ⊆ F \ L := by
        intro a ha
        exact Finset.mem_sdiff.mpr ⟨hVF ha, (Finset.mem_sdiff.mp (hVEL ha)).2⟩
      have avoidU (a : Fin G.n) (ha : a ∈ E)
          (hp : f a = 0 ∨ f a = 2 ∨ f a = 3) : a ∈ F := by
        refine (memF a).mpr ⟨ha, ?_⟩
        intro ea
        rw [ea, hfu] at hp
        rcases hp with hp | hp | hp
        · exact (by decide : (5 : Fin 6) ≠ 0) hp
        · exact (by decide : (5 : Fin 6) ≠ 2) hp
        · exact (by decide : (5 : Fin 6) ≠ 3) hp
      have hvz : Within G.graph (fun a => a ∈ F ∧ (f a = 0 ∨ f a = 2)) v z := by
        apply hzh.reverse.mono
        intro a ha
        rcases ha.2 with e | e
        · exact ⟨avoidU a ha.1 (Or.inr (Or.inl e)), Or.inr e⟩
        · exact ⟨avoidU a ha.1 (Or.inl e), Or.inl e⟩
      have hvt : Within G.graph (fun a => a ∈ F ∧ (f a = 0 ∨ f a = 3)) v t := by
        apply htv.reverse.mono
        intro a ha
        rcases ha.2 with e | e
        · exact ⟨avoidU a ha.1 (Or.inr (Or.inr e)), Or.inr e⟩
        · exact ⟨avoidU a ha.1 (Or.inl e), Or.inl e⟩
      obtain ⟨X, Y, W, hzX, htY, hXYL, hXY, hVW, hWFL, hconn, hXYe, hWX, hWY⟩ :=
        PaperFour.TransferSharedArmRim.transfer_shared_arm_rim
          G D (K ∪ {u}) V₀ z t v f l hzt hl hLF hVFL hv₀ hconn₀ hfv hpalL hvz hvt
      have heq : X ∪ Y = L := hXYL
      have hxL : X ⊆ L := by
        intro a ha
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inl ha)
      have hyL : Y ⊆ L := by
        intro a ha
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inr ha)
      have apart {S : Finset (Fin G.n)} (hs : S ⊆ L) : Disjoint S W := by
        apply Finset.disjoint_left.mpr
        intro a ha hw
        exact (Finset.mem_sdiff.mp (hWFL hw)).2 (hs ha)
      have hWF : W ⊆ F := by
        intro a ha
        exact (Finset.mem_sdiff.mp (hWFL ha)).1
      have hzu : G.graph.Adj z u :=
        hzEdge u (by simp) (by rw [he]; exact huv)
      exact ⟨X, Y, W, hxL.trans hLF, hyL.trans hLF, hWF, hzX, htY, hVW, hXY,
        apart hxL, apart hyL, hconn X (Or.inl rfl), hconn Y (Or.inr (Or.inl rfl)),
        hconn W (Or.inr (Or.inr rfl)), hXYe, ⟨u, by simp, z, hzX, hzu.symm⟩, hWX, hWY⟩
  obtain ⟨X, Y, V, hXF, hYF, hVF', hzX, htY, hVV, hXY, hXV, hYV,
    hconnX, hconnY, hconnV, hXYe, huX, hVX, hVY⟩ := packet
  have hvV := hVV hv₀
  have out {S : Finset (Fin G.n)} (hs : S ⊆ F) :
      Disjoint S R ∧ Disjoint S Kc ∧ Disjoint S {u} := by
    refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
      Finset.disjoint_left.mpr ?_⟩
    · intro a ha hr
      have haE : a ∈ D \ (R ∪ Kc) := ((memF a).mp (hs ha)).1
      exact (Finset.mem_sdiff.mp haE).2 (Finset.mem_union.mpr (Or.inl hr))
    · intro a ha hk
      have haE : a ∈ D \ (R ∪ Kc) := ((memF a).mp (hs ha)).1
      exact (Finset.mem_sdiff.mp haE).2 (Finset.mem_union.mpr (Or.inr hk))
    · intro a ha hu
      exact ((memF a).mp (hs ha)).2 (Finset.mem_singleton.mp hu)
  obtain ⟨hXR, hXK, hXu⟩ := out hXF
  obtain ⟨hYR, hYK, hYu⟩ := out hYF
  obtain ⟨hVR, hVK, hVu⟩ := out hVF'
  have huRd : Disjoint ({u} : Finset (Fin G.n)) R := by
    apply Finset.disjoint_left.mpr
    intro a ha hr
    rw [Finset.mem_singleton.mp ha] at hr
    exact huNotR hr
  have huKd : Disjoint ({u} : Finset (Fin G.n)) Kc := by
    apply Finset.disjoint_left.mpr
    intro a ha hk
    rw [Finset.mem_singleton.mp ha] at hk
    exact huNotKc hk
  have trace {S : Finset (Fin G.n)} (hs : S ⊆ F) {a : Fin G.n}
      (ha : a ∈ S) (haT : a ∈ T)
      (hz' : z ∈ S → z = a) (ht' : t ∈ S → t = a) (hv' : v ∈ S → v = a) :
      S ∩ T = {a} := by
    obtain ⟨hsR, hsK, hsu⟩ := out hs
    apply Finset.ext
    intro w
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwT⟩
      simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hwT
      rcases hwT with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((Finset.disjoint_left.mp hsR) hw hpR).elim
      · exact ((Finset.disjoint_left.mp hsR) hw hqR).elim
      · exact hz' hw
      · exact ht' hw
      · exact ((Finset.disjoint_left.mp hsu) hw (Finset.mem_singleton.mpr rfl)).elim
      · exact hv' hw
      · exact ((Finset.disjoint_left.mp hsK) hw hcK).elim
    · intro e
      rw [e]
      exact ⟨ha, haT⟩
  have hXT : X ∩ T = {z} :=
    trace hXF hzX hzT (fun _ => rfl)
      (fun ha => ((Finset.disjoint_left.mp hXY) ha htY).elim)
      (fun ha => ((Finset.disjoint_left.mp hXV) ha hvV).elim)
  have hYT : Y ∩ T = {t} :=
    trace hYF htY htT
      (fun ha => ((Finset.disjoint_left.mp hXY) hzX ha).elim) (fun _ => rfl)
      (fun ha => ((Finset.disjoint_left.mp hYV) ha hvV).elim)
  have hVT' : V ∩ T = {v} :=
    trace hVF' hvV hvT
      (fun ha => ((Finset.disjoint_left.mp hXV) hzX ha).elim)
      (fun ha => ((Finset.disjoint_left.mp hYV) htY ha).elim) (fun _ => rfl)
  have hpair : ([R,X,Y,{u},V,Kc] : List (Finset (Fin G.n))).Pairwise Disjoint := by
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
    · intro B hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact hXR.symm
      · exact hYR.symm
      · exact huRd.symm
      · exact hVR.symm
      · exact hRK
    · intro B hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hXY
      · exact hXu
      · exact hXV
      · exact hXK
    · intro B hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact hYu
      · exact hYV
      · exact hYK
    · intro B hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hVu.symm
      · exact huKd
    · intro B hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst B
      exact hVK
    · intro B hb
      simp at hb
  have hzc : G.graph.Adj z c := by
    apply hzEdge c (by simp)
    intro e
    rw [← e] at hh
    simp [huc.symm, hvc.symm] at hh
  have intoD {S : Finset (Fin G.n)} (hs : S ⊆ F) : S ⊆ D := by
    intro a ha
    have ham : a ∈ D \ (K ∪ {u}) := hs ha
    exact (Finset.mem_sdiff.mp ham).1
  exact ⟨X, Y, V, Finset.union_subset (Finset.union_subset (intoD hXF) (intoD hYF))
      (intoD hVF'), hVV, hXT, hYT, hVT', hpair, hconnX, hconnY, hconnV,
    flip (liftTouch (sing hzX) hpqR hzR), flip (liftTouch (sing htY) hpqR htR),
    hXYe, liftTouch (by intro a ha; exact ha) hpqR huR, huX,
    ⟨u, by simp, t, htY, hutEdge⟩, hVX, hVY, ⟨c, hcK, z, hzX, hzc.symm⟩⟩

end PaperFour.TransferCompleteArmOwnership

#print axioms PaperFour.TransferCompleteArmOwnership.transfer_complete_arm_ownership
