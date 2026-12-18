import PaperFour.RouteLiterature
import PaperFour.CutFailureWheelFromPublishedWeb
import PaperFour.CertifiedWheelEulerBudget
import PaperFour.CriticalSixRootTableGoodFromCertifiedWheels
import PaperFour.CriticalSixSingleSideCliqueDiskCapFromWheelInputs

namespace PaperFour.DenseLiterature
open C21 C21.Graph Finset
open scoped Classical

abbrev K33 : SimpleGraph (Fin 6) := PaperFour.RouteLiterature.K33
abbrev planar (Z : Type) (J : SimpleGraph Z) : Prop := PaperFour.RouteLiterature.planar Z J
abbrev cone {n : Nat} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Option (Fin n)) :=
  PaperFour.RouteLiterature.cone H S

abbrev coneOn (X : Type) (H : SimpleGraph X) (S : Finset X) : SimpleGraph (Option X) :=
  SimpleGraph.fromRel (fun x y : Option X =>
    (∃ u v : X, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u))

abbrev addPin {n : Nat} (H : SimpleGraph (Fin n)) (x : Fin n) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => H.Adj u v ∨ (u = x ∧ v ∈ S))

/-- Explicit published literature premises for the complete Paper 4 theorem (Stable + Dense branches).
`planar` uses Wagner's (1937) forbidden-minor characterization (`¬ IsMinor K₅ ∧ ¬ IsMinor K₃,₃`).
Every field corresponds directly to a cited theorem in `main.tex`:
- `route`: FMW (2013, Lem. 2) web, planar Euler bound, RSST (1997) 4CT, RST (1993, (3.4)-(3.5)) tripod.
- `fmw6`: Fabila-Monroy & Wood (2013, Thm 6) + Tutte/Whitney peripheral facial cycles in 3-connected planar graphs (`main.tex` lines 2059-2064).
- `niuzhang`: Niu & Zhang (2009, Thm 1.10, `k = 5`).
- `kriesell_mohr`: Kriesell & Mohr (2022, Def. 1 & Thm 7).
- `martinsson_steiner`: Martinsson & Steiner (2024, Thm 1.3).
- `whitney_faces`: Whitney (1932) unique facial structure of 3-connected planar graphs.
- `planar_deg5_rot`: planar cyclic rotation around a degree-5 vertex w.r.t. nonseparating triangles.
- `whitney_paste`: Whitney (1932) 2-face pasting (`lem:paste(a)`) of two single-pin extensions onto a 3-connected triangle core with connected interior `E`.
- `disk_glue5`: planar gluing of two outer-5-cycle disks along their boundary 5-cycle. -/
structure Literature (G : Graph) : Prop where
  route : PaperFour.RouteLiterature.Literature G
  fmw6 : ∀ (n : ℕ) (U : Finset (Fin n)) (H : SimpleGraph (Fin n)) (r : Fin 4 → Fin n),
    4 < U.card → (∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U) →
    (∀ D : Finset (Fin n), D ⊆ U → D.card ≤ 3 →
      ∀ x ∈ U \ D, ∀ y ∈ U \ D, Within H (fun z => z ∈ U \ D) x y) →
    Function.Injective r → (∀ i, r i ∈ U) →
    (∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) H, ∀ i, M.bag i (r i)) ∨
    (∃ (m : ℕ) (q : Fin m → Fin n), 4 ≤ m ∧ Function.Injective q ∧ (∀ i, q i ∈ U) ∧
      (∀ i, ∃ j, q j = r i) ∧
      (∀ i j, H.Adj (q i) (q j) ↔ (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) ∧
      (∀ x ∈ U \ univ.image q, ∀ y ∈ U \ univ.image q, Within H (fun z => z ∈ U \ univ.image q) x y) ∧
      planar (Option (Fin n)) (cone H (univ.image q)))
  niuzhang : ∀ (H : Graph) (A B C : Finset (Fin H.n)),
    KConnected 7 H →
    (∀ Q ∈ [A, B, C], Q.card = 5 ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.graph.Adj u v)) →
    (A ∩ B).card ≤ 3 → (A ∩ C).card ≤ 3 → (B ∩ C).card ≤ 3 →
    C21.IsMinor (⊤ : SimpleGraph (Fin 7)) H.graph ∨
    ∃ a b : Fin H.n, a ≠ b ∧
      planar (Fin H.n) (SimpleGraph.fromRel (fun x y =>
        x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.graph.Adj x y))
  kriesell_mohr : ∀ (J : C21.Graph) (s : Fin 5 → Fin J.n) (g : Fin J.n → Fin 5)
    (D : SimpleGraph (Fin 5)),
    Function.Injective s →
    (∀ u v : Fin J.n, J.graph.Adj u v → g u ≠ g v) →
    (∀ i : Fin 5, g (s i) = i) →
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ D.Adj p.1 p.2)).card ≤ 6 →
    (∀ i j : Fin 5, D.Adj i j → Within J.graph (fun z : Fin J.n => g z = i ∨ g z = j) (s i) (s j)) →
    ∃ M : C21.Model D J.graph, ∀ i : Fin 5, M.bag i (s i)
  martinsson_steiner : ∀ (H : Finset (Fin G.n)) (s : Fin 5 → Fin G.n),
    Function.Injective s → (∀ i, s i ∈ H) →
    (∀ i j, G.graph.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) →
    (∃ g : Fin G.n → Fin 4, ∀ x ∈ H, ∀ y ∈ H, G.graph.Adj x y → g x ≠ g y) →
    (∀ g : Fin G.n → Fin 4, (∀ x ∈ H, ∀ y ∈ H, G.graph.Adj x y → g x ≠ g y) →
      ((univ : Finset (Fin 5)).image (fun i => g (s i))).card = 4) →
    ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G.graph,
      (∀ i x, M.bag i x → x ∈ H) ∧ (∀ i, ∃ j, M.bag i (s j))
  whitney_faces : ∀ (V : Finset (Fin G.n)) (H : SimpleGraph (Fin G.n)),
    3 < V.card → (∀ u v, H.Adj u v → u ∈ V ∧ v ∈ V) →
    (∀ R : Finset (Fin G.n), R ⊆ V → R.card ≤ 2 →
      ∀ u ∈ V \ R, ∀ v ∈ V \ R, Within H (fun z => z ∈ V \ R) u v) →
    planar (Fin G.n) H →
    ∃ faces : Finset (Finset (Fin G.n)),
      (∀ Q ∈ faces, Q ⊆ V) ∧
      (∀ Q ⊆ V, Q.card = 3 → (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.Adj u v) →
        (∀ u ∈ V \ Q, ∀ v ∈ V \ Q, Within H (fun z => z ∈ V \ Q) u v) → Q ∈ faces) ∧
      (∀ u v, H.Adj u v → (faces.filter (fun Q => u ∈ Q ∧ v ∈ Q)).card ≤ 2) ∧
      (∀ (x : Fin G.n) (S : Finset (Fin G.n)), x ∉ V → S ⊆ V →
        planar (Fin G.n) (addPin H x S) → ∃ Q ∈ faces, S ⊆ Q) ∧
      (∀ Q ∈ faces, planar (Option (Fin G.n)) (cone H Q))
  planar_deg5_rot : ∀ (X : Type) [Fintype X] (K : SimpleGraph X) (S N : Finset X) (v : X),
    planar X K → (∀ x y, K.Adj x y → x ∈ S ∧ y ∈ S) → v ∈ S →
    N.card = 5 → (∀ x, x ∈ N ↔ K.Adj v x) →
    ∃ q : Fin 5 → X, Function.Injective q ∧ (∀ x, x ∈ N ↔ ∃ i, q i = x) ∧
      (∀ i j, K.Adj (q i) (q j) →
        (let D : Finset X := {v, q i, q j};
          ∀ x ∈ S \ D, ∀ y ∈ S \ D, Within K (fun w => w ∈ S \ D) x y) →
        i + 1 = j ∨ j + 1 = i)
  whitney_paste : ∀ (E : Finset (Fin G.n)) (a b c x y : Fin G.n) (J : SimpleGraph (Fin G.n)),
    [a, b, c, x, y].Nodup →
    Disjoint E ({a, b, c, x, y} : Finset (Fin G.n)) →
    (∀ u ∈ E, ∀ v ∈ E, Within G.graph (fun z => z ∈ E) u v) →
    let C : Finset (Fin G.n) := {a, b, c}
    let V := E ∪ C
    3 < V.card →
    (∀ u v : Fin G.n, J.Adj u v ↔ u ∈ V ∧ v ∈ V ∧
      (((u ∈ E ∨ v ∈ E) ∧ G.graph.Adj u v) ∨ (u ∈ C ∧ v ∈ C ∧ u ≠ v))) →
    (∀ R : Finset (Fin G.n), R ⊆ V → R.card ≤ 2 →
      ∀ u ∈ V \ R, ∀ v ∈ V \ R, Within J (fun z => z ∈ V \ R) u v) →
    let Sx := insert a (insert b (E.filter (fun v => G.graph.Adj v x)))
    let Sy := insert b (insert c (E.filter (fun v => G.graph.Adj v y)))
    planar (Fin G.n) (addPin J x Sx) →
    planar (Fin G.n) (addPin J y Sy) →
    let r : Fin 5 → Fin G.n := ![a, x, b, y, c]
    let S := (univ : Finset (Fin 5)).image r
    let U := E ∪ S
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun u v : Fin G.n =>
      (u ∈ U ∧ v ∈ U ∧ G.graph.Adj u v ∧ (u ∈ E ∨ v ∈ E)) ∨
        ∃ i : Fin 5, u = r i ∧ v = r (i + 1))
    planar (Option (Fin G.n)) (cone H S)
  disk_glue5 : ∀ (X : Type) [Fintype X] (U V : Finset X) (t : Fin 5 → X) (J K : SimpleGraph X),
    Function.Injective t →
    let D := (univ : Finset (Fin 5)).image t
    Disjoint U V → Disjoint U D → Disjoint V D →
    (∀ x y, J.Adj x y → x ∈ U ∪ D ∧ y ∈ U ∪ D) →
    (∀ x y, K.Adj x y → x ∈ V ∪ D ∧ y ∈ V ∪ D) →
    (∀ i j, J.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) →
    (∀ i j, K.Adj (t i) (t j) ↔ i + 1 = j ∨ j + 1 = i) →
    planar (Option X) (coneOn X J D) →
    planar (Option X) (coneOn X K D) →
    planar X (J ⊔ K)

/-- Reusable ambient context for every dense 7-cut case (`α(G[T]) ≤ 2`). -/
structure DenseCut (G : Graph) (T A B : Finset (Fin G.n)) : Prop where
  crit : SevenColour.CriticalAt 6 G
  conn : KConnected 7 G
  card : T.card = 7
  cut : PaperFour.Cut G T
  nontriv : ∀ v, G.neighbours v ≠ T
  ind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2
  sep : G.Separated A B
  cardA : 3 ≤ A.card
  cardB : 3 ≤ B.card
  part : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B
  connA : ∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y
  connB : ∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y
  bdA : G.boundary A = T
  bdB : G.boundary B = T
  hitA : ∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t
  hitB : ∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t

theorem DenseCut.swap {G : Graph} {T A B : Finset (Fin G.n)} (h : DenseCut G T A B) :
    DenseCut G T B A where
  crit := h.crit
  conn := h.conn
  card := h.card
  cut := h.cut
  nontriv := h.nontriv
  ind := h.ind
  sep := ⟨h.sep.1.symm, fun x hx y hy e => h.sep.2 y hy x hx e.symm⟩
  cardA := h.cardB
  cardB := h.cardA
  part := fun x => (h.part x).trans and_comm
  connA := h.connB
  connB := h.connA
  bdA := h.bdB
  bdB := h.bdA
  hitA := h.hitB
  hitB := h.hitA

theorem DenseCut.disjointA {G : Graph} {T A B : Finset (Fin G.n)} (h : DenseCut G T A B) :
    Disjoint A T :=
  Finset.disjoint_left.mpr (fun x hx ht => ((h.part x).mp ht).1 hx)

theorem DenseCut.disjointB {G : Graph} {T A B : Finset (Fin G.n)} (h : DenseCut G T A B) :
    Disjoint B T :=
  h.swap.disjointA

theorem DenseCut.nonemptyA {G : Graph} {T A B : Finset (Fin G.n)} (h : DenseCut G T A B) :
    A.Nonempty :=
  Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h.cardA)

theorem DenseCut.nonemptyB {G : Graph} {T A B : Finset (Fin G.n)} (h : DenseCut G T A B) :
    B.Nonempty :=
  h.swap.nonemptyA

/-- Convert `X ⊆ A ∪ T ∧ X ∩ T = {a, b}` ↔ `a ∈ X ∧ b ∈ X ∧ X ⊆ insert a (insert b A)`. -/
theorem carrier_iff_insert {G : Graph} {A T X : Finset (Fin G.n)} {a b : Fin G.n}
    (hAT : Disjoint A T) (haT : a ∈ T) (hbT : b ∈ T) :
    (X ⊆ A ∪ T ∧ X ∩ T = {a, b}) ↔ (a ∈ X ∧ b ∈ X ∧ X ⊆ insert a (insert b A)) := by
  constructor
  · rintro ⟨hsub, hinter⟩
    have haX : a ∈ X := by
      have ha : a ∈ X ∩ T := by rw [hinter]; simp
      exact (Finset.mem_inter.mp ha).1
    have hbX : b ∈ X := by
      have hb : b ∈ X ∩ T := by rw [hinter]; simp
      exact (Finset.mem_inter.mp hb).1
    refine ⟨haX, hbX, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hxA | hxT
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxA)
    · have : x ∈ ({a, b} : Finset (Fin G.n)) := hinter ▸ Finset.mem_inter.mpr ⟨hx, hxT⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
  · rintro ⟨haX, hbX, hsub⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
      · exact Finset.mem_union_right _ haT
      · rcases Finset.mem_insert.mp hx1 with rfl | hxA
        · exact Finset.mem_union_right _ hbT
        · exact Finset.mem_union_left _ hxA
    · ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxX, hxT⟩
        rcases Finset.mem_insert.mp (hsub hxX) with rfl | hx1
        · exact Or.inl rfl
        · rcases Finset.mem_insert.mp hx1 with rfl | hxA
          · exact Or.inr rfl
          · exact (Finset.disjoint_left.mp hAT hxA hxT).elim
      · rintro (rfl | rfl)
        · exact ⟨haX, haT⟩
        · exact ⟨hbX, hbT⟩

/-- One-side `good A f` certificate for `DenseAlternatives` / `CriticalSixRootTableGoodFromCertifiedWheels`. -/
theorem dense_root_table_good_one_side {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : PaperFour.RouteLiterature.Literature G)
    (t : Fin 7 → Fin G.n) (f : Fin 7 → Fin 7 → Bool)
    (hinj : Function.Injective t) (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hf : ∀ i j : Fin 7, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j))) :
    let linked := fun (a b c d : Fin 7) =>
      ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
        X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧
        (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z : Fin G.n => z ∈ X) x y) ∧
        (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z : Fin G.n => z ∈ Y) x y)
    (∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup → ¬ linked a b c d → f i j = true →
      [a, b, c, d].any (f k) = false ∧ f a c = false ∧ f a d = false ∧ f b c = false ∧ f b d = false) ∧
    (∀ a b c d : Fin 7, [a, b, c, d].Nodup →
      ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) →
      linked a b c d ∧ linked a c b d ∧ linked a d b c →
      let R := ([a, b, c, d] : List (Fin 7)).toFinset
      ∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph,
        (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ (i : ↥R) (x : Fin G.n), M.bag i x → x ∈ A ∪ R.image t)) := by
  have hAT := h.disjointA
  refine PaperFour.CriticalSixRootTableGoodFromCertifiedWheels.critical_six_root_table_good_from_certified_wheels
    G A B T t f h.crit h.conn h.sep h.nonemptyB (le_trans (by decide) h.cardA) h.bdA h.card
    hinj hrange hf ?_ ?_ lit.four
  · intro r hr hnot
    refine PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
      G A B T (fun i => t (r i)) h.conn h.card (hinj.comp hr)
      (by intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (hrange _).mpr ⟨r i, rfl⟩)
      hAT (by rw [h.bdA]) h.sep h.nonemptyB ?_ lit.web
    rintro ⟨X, Y, hXsub, hYsub, hdis, hXint, hYint, hwithin⟩
    have hX := (carrier_iff_insert hAT ((hrange _).mpr ⟨r 0, rfl⟩) ((hrange _).mpr ⟨r 2, rfl⟩)).mp ⟨hXsub, hXint⟩
    have hY := (carrier_iff_insert hAT ((hrange _).mpr ⟨r 1, rfl⟩) ((hrange _).mpr ⟨r 3, rfl⟩)).mp ⟨hYsub, hYint⟩
    exact hnot ⟨X, Y, hdis, hX.1, hX.2.1, hY.1, hY.2.1, hX.2.2, hY.2.2,
      hwithin X (by simp), hwithin Y (by simp)⟩
  · intro C s hs hdis hpl
    have hb := PaperFour.CertifiedWheelEulerBudget.certified_wheel_euler_budget
      G C 4 s (Or.inr rfl) hs hdis hpl lit.euler
    omega

/-- Omitted-pair / disk-restriction rule on both sides `A, B` (in the exact format expected by
`FamilyOne`, `C7`, `C8`, `C10`, `C11`, `C12`, `H4`). -/
theorem dense_omitted_pair_rule {G : Graph} {T A B : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : PaperFour.RouteLiterature.Literature G)
    (t : Fin 7 → Fin G.n) (hinj : Function.Injective t)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, t i = x) :
    let pair := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) =>
      ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
        X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧
        (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
        (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)
    ∀ U ∈ [A, B], ∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup →
      ¬ pair U a b c d → ¬ G.graph.Adj (t i) (t j) →
      (∀ u ∈ [a, b, c, d], G.graph.Adj (t k) (t u)) ∧
        G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t a) (t d) ∧
        G.graph.Adj (t b) (t c) ∧ G.graph.Adj (t b) (t d) := by
  let f : Fin 7 → Fin 7 → Bool := fun x y => decide (x ≠ y ∧ ¬ G.graph.Adj (t x) (t y))
  have hf : ∀ x y : Fin 7, x ≠ y → (f x y = true ↔ ¬ G.graph.Adj (t x) (t y)) := by
    intro x y hne
    simp [f, hne]
  have hfalse : ∀ x y : Fin 7, x ≠ y → f x y = false → G.graph.Adj (t x) (t y) := by
    intro x y hne hfx
    by_contra hna
    have := (hf x y hne).mpr hna
    rw [hfx] at this
    cases this
  have oneSide : ∀ (X Y : Finset (Fin G.n)), DenseCut G T X Y →
      ∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup →
        ¬ (∃ P Q : Finset (Fin G.n), Disjoint P Q ∧ t a ∈ P ∧ t b ∈ P ∧ t c ∈ Q ∧ t d ∈ Q ∧
          P ⊆ insert (t a) (insert (t b) X) ∧ Q ⊆ insert (t c) (insert (t d) X) ∧
          (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
          (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v)) →
        ¬ G.graph.Adj (t i) (t j) →
        (∀ u ∈ [a, b, c, d], G.graph.Adj (t k) (t u)) ∧
          G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t a) (t d) ∧
          G.graph.Adj (t b) (t c) ∧ G.graph.Adj (t b) (t d) := by
    intro X Y hXY a b c d i j k hnd hnp hnij
    have hne : (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ i ∧ a ≠ j ∧ a ≠ k) ∧
        (b ≠ c ∧ b ≠ d ∧ b ≠ i ∧ b ≠ j ∧ b ≠ k) ∧
        (c ≠ d ∧ c ≠ i ∧ c ≠ j ∧ c ≠ k) ∧
        (d ≠ i ∧ d ≠ j ∧ d ≠ k) ∧ (i ≠ j ∧ i ≠ k) ∧ j ≠ k := by
      simpa [List.nodup_cons, and_assoc, and_left_comm, and_comm] using hnd
    have hgood := (dense_root_table_good_one_side hXY lit t f hinj hrange hf).1
      a b c d i j k hnd hnp ((hf i j hne.2.2.2.2.1.1).mpr hnij)
    rcases hgood with ⟨hany, hac, had, hbc, hbd⟩
    refine ⟨?_,
      hfalse a c hne.1.2.1 hac, hfalse a d hne.1.2.2.1 had,
      hfalse b c hne.2.1.1 hbc, hfalse b d hne.2.1.2.1 hbd⟩
    intro u hu
    have hfk : f k u = false := by
      have := List.any_eq_false.mp hany u hu
      exact Bool.eq_false_iff.mpr this
    have hku : k ≠ u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hne.1.2.2.2.2.2.symm
      · exact hne.2.1.2.2.2.2.symm
      · exact hne.2.2.1.2.2.2.symm
      · exact hne.2.2.2.1.2.2.symm
    exact hfalse k u hku hfk
  dsimp only
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with hUA | hUB
  · rw [hUA]; exact oneSide A B h
  · rw [hUB]; exact oneSide B A h.swap

/-- Single-side clique-disk cap (`lem:clique-disks(a)`): `F.card ≤ 2`. -/
theorem dense_single_side_clique_disk_cap {G : Graph} {T A B W F : Finset (Fin G.n)}
    (h : DenseCut G T A B) (lit : Literature G) (r : Fin 3 → Fin G.n)
    (hW : W.card = 4) (hr : Function.Injective r)
    (hWr : Disjoint W ((univ : Finset (Fin 3)).image r))
    (hTr : T = W ∪ (univ : Finset (Fin 3)).image r)
    (hFW : F ⊆ W) (hclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v)
    (hfail : ∀ x ∈ F, ¬ (∃ X Y : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Disjoint X Y ∧
      X ∩ T = {r 0, r 1} ∧ Y ∩ T = {r 2, x} ∧
      (∀ Q ∈ [X, Y], ∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v))) :
    F.card ≤ 2 := by
  refine PaperFour.CriticalSixSingleSideCliqueDiskCapFromWheelInputs.critical_six_single_side_clique_disk_cap_from_wheel_inputs
    G A B T W F r h.crit h.conn h.cut h.sep h.nonemptyB (le_trans (by decide) h.cardA) h.bdA h.card
    hW hr hWr hTr hFW hclique hfail ?_ lit.whitney_faces lit.route.euler
  intro E t hEB hbd ht D hDt hnot
  have hEdis : Disjoint E (G.boundary E) :=
    Finset.disjoint_left.mpr (fun x hx hbdx => (PaperFour.Bundle.boundary_mem_iff.mp hbdx).1 hx)
  exact PaperFour.CutFailureWheelFromPublishedWeb.cut_failure_wheel_from_published_web
    G E B (G.boundary E) t h.conn hbd ht hDt hEdis (Subset.refl _) hEB h.nonemptyB hnot lit.route.web

/-- Adapter converting `Literature.kriesell_mohr` (Graph-domain) to the `Finset`-domain
5-root Kempe-packing callback consumed by `C10`, `C11`, and `C12`. -/
theorem dense_kriesell_mohr_finset {G : Graph} (lit : Literature G)
    (D : Finset (Fin G.n)) (s : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5)
    (J : Finset (Fin 5 × Fin 5)) (K : SimpleGraph (Fin 5))
    (hs : ∀ i : Fin 5, s i ∈ D ∧ c (s i) = i)
    (hc : ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y)
    (hJord : ∀ e ∈ J, e.1 < e.2)
    (hK : ∀ i j : Fin 5, K.Adj i j ↔ (i, j) ∈ J ∨ (j, i) ∈ J)
    (hJcard : J.card ≤ 6)
    (hpaths : ∀ e ∈ J, Within G.graph (fun x => x ∈ D ∧ (c x = e.1 ∨ c x = e.2)) (s e.1) (s e.2)) :
    ∃ N : C21.Model K G.graph,
      (∀ i : Fin 5, N.bag i (s i)) ∧ (∀ (i : Fin 5) (x : Fin G.n), N.bag i x → x ∈ D) := by
  let eD : Fin D.card ≃ ↥D := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let H : C21.Graph := ⟨D.card, SimpleGraph.comap (fun i => (eD i).val) G.graph⟩
  let s' : Fin 5 → Fin H.n := fun i => eD.symm ⟨s i, (hs i).1⟩
  let g' : Fin H.n → Fin 5 := fun x => c (eD x).val
  have hs'_val (i : Fin 5) : (eD (s' i)).val = s i := by simp [s']
  have hs'_inj : Function.Injective s' := by
    intro i j hij
    have hEq : s i = s j := by
      have := congrArg (fun z => (eD z).val) hij
      simpa [hs'_val] using this
    have hci := (hs i).2
    have hcj := (hs j).2
    rw [hEq] at hci
    exact hci.symm.trans hcj
  have hg'_prop : ∀ u v : Fin H.n, H.graph.Adj u v → g' u ≠ g' v := fun u v huv =>
    hc (eD u).val (eD u).property (eD v).val (eD v).property huv
  have hg'_root : ∀ i : Fin 5, g' (s' i) = i := fun i => by
    simp only [g', hs'_val, (hs i).2]
  have hKcard : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
      (fun p : Fin 5 × Fin 5 => p.1 < p.2 ∧ K.Adj p.1 p.2)).card ≤ 6 := by
    refine le_trans (Finset.card_le_card ?_) hJcard
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hlt, hadj⟩
    rcases (hK p.1 p.2).mp hadj with hmem | hmem
    · exact hmem
    · have := hJord (p.2, p.1) hmem
      exact (not_lt.mpr (le_of_lt hlt) this).elim
  have liftWithin {P : Fin G.n → Prop} {a b : Fin G.n}
      (w : Within G.graph (fun x => x ∈ D ∧ P x) a b) :
      ∀ (ha : a ∈ D) (hb : b ∈ D),
        Within H.graph (fun z => P (eD z).val) (eD.symm ⟨a, ha⟩) (eD.symm ⟨b, hb⟩) := by
    induction w with
    | refl hpa =>
      intro ha hb
      have : (⟨a, ha⟩ : ↥D) = ⟨a, hb⟩ := Subtype.ext rfl
      rw [this]
      exact .refl (by simpa using hpa.2)
    | @step x y w' hxy hpy ih =>
      intro ha hb
      have hxD : x ∈ D := by
        cases w' with
        | refl hpa => exact hpa.1
        | step _ _ hpx => exact hpx.1
      refine .step (ih ha hxD) ?_ (by simpa using hpy.2)
      change G.graph.Adj (eD (eD.symm ⟨x, hxD⟩)).val (eD (eD.symm ⟨y, hb⟩)).val
      simpa using hxy
  have hHpaths : ∀ i j : Fin 5, K.Adj i j →
      Within H.graph (fun z : Fin H.n => g' z = i ∨ g' z = j) (s' i) (s' j) := by
    intro i j hij
    rcases (hK i j).mp hij with hmem | hmem
    · exact liftWithin (hpaths (i, j) hmem) (hs i).1 (hs j).1
    · have w := liftWithin (hpaths (j, i) hmem) (hs j).1 (hs i).1
      exact C21.Within.reverse (C21.Within.mono (fun _ h => h.symm) w)
  obtain ⟨M, hMroot⟩ := lit.kriesell_mohr H s' g' K hs'_inj hg'_prop hg'_root hKcard hHpaths
  let bag : Fin 5 → Fin G.n → Prop := fun i x => ∃ z : Fin H.n, (eD z).val = x ∧ M.bag i z
  have hbag_nonempty (i : Fin 5) : ∃ x, bag i x :=
    ⟨s i, s' i, hs'_val i, hMroot i⟩
  have hbag_excl : ∀ {i j x}, bag i x → bag j x → i = j := by
    rintro i j x ⟨z1, hz1, hm1⟩ ⟨z2, hz2, hm2⟩
    have hz : z1 = z2 := eD.injective (Subtype.ext (hz1.trans hz2.symm))
    subst hz
    exact M.exclusive hm1 hm2
  have hbag_conn : ∀ {i x y}, bag i x → bag i y → Within G.graph (bag i) x y := by
    rintro i x y ⟨z1, rfl, hm1⟩ ⟨z2, rfl, hm2⟩
    have w := M.connected hm1 hm2
    clear hm1 hm2
    induction w with
    | refl h0 => exact .refl ⟨_, rfl, h0⟩
    | step _ e h1 ih => exact .step ih e ⟨_, rfl, h1⟩
  have hbag_adj : ∀ {i j}, K.Adj i j → ∃ x y, bag i x ∧ bag j y ∧ G.graph.Adj x y := by
    intro i j hij
    obtain ⟨z1, z2, hm1, hm2, hadj⟩ := M.contact hij
    exact ⟨(eD z1).val, (eD z2).val, ⟨z1, rfl, hm1⟩, ⟨z2, rfl, hm2⟩, hadj⟩
  refine ⟨⟨bag, hbag_nonempty, hbag_excl, hbag_conn, hbag_adj⟩, ?_, ?_⟩
  · intro i
    exact ⟨s' i, hs'_val i, hMroot i⟩
  · rintro i x ⟨z, rfl, _⟩
    exact (eD z).property

/-- Convert `SpecialGroups` symmetric edge-list membership to ordered `(i, j) ∈ M ↔ i < j ∧ ¬ Adj`. -/
theorem edge_list_ordered_iff {G : Graph} {t : Fin 7 → Fin G.n}
    (M : List (Fin 7 × Fin 7)) (hord : ∀ e ∈ M, e.1 < e.2)
    (hsym : ∀ i j : Fin 7, i ≠ j → ((M.contains (i, j) || M.contains (j, i)) = true ↔ ¬ G.graph.Adj (t i) (t j))) :
    ∀ i j : Fin 7, (i, j) ∈ M ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
  intro i j
  constructor
  · intro hmem
    have hlt : i < j := hord (i, j) hmem
    refine ⟨hlt, (hsym i j (ne_of_lt hlt)).mp ?_⟩
    simp [hmem]
  · rintro ⟨hlt, hna⟩
    have hbor := (hsym i j (ne_of_lt hlt)).mpr hna
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hbor
    rcases hbor with h1 | h2
    · exact h1
    · exact (not_lt.mpr (le_of_lt hlt) (hord (j, i) h2)).elim

#print axioms dense_root_table_good_one_side
#print axioms dense_omitted_pair_rule
#print axioms dense_single_side_clique_disk_cap
#print axioms dense_kriesell_mohr_finset
#print axioms edge_list_ordered_iff
end PaperFour.DenseLiterature
