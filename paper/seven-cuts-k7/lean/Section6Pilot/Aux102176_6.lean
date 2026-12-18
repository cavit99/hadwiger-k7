import Section6Pilot.Rest102176
namespace Section6Pilot.Assemble102176
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask102176 Attach102176 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem aux58414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58414 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58414 (by decide)]
  rfl

theorem aux58415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58415 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58415 (by decide)]
  rfl

theorem aux58416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58416 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58416 (by decide)]
  rfl

theorem aux58417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58417 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58417 (by decide)]
  rfl

theorem aux58418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58418 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58418 (by decide)]
  rfl

theorem aux58419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58419 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58419 (by decide)]
  rfl

theorem aux58420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58420 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58420 (by decide)]
  rfl

theorem aux58421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58421 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58421 (by decide)]
  rfl

theorem aux58422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58422 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58422 (by decide)]
  rfl

theorem aux58423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58423 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58423 (by decide)]
  rfl

theorem aux58424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58424 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58424 (by decide)]
  rfl

theorem aux58425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58425 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58425 (by decide)]
  rfl

theorem aux58426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58426 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58426 (by decide)]
  rfl

theorem aux58427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58427 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58427 (by decide)]
  rfl

theorem aux58428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58428 (by decide)]
  rfl

theorem aux58429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58429 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58429 (by decide)]
  rfl

theorem aux58430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58430 (by decide)]
  rfl

theorem aux58431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58431 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58431 (by decide)]
  rfl

theorem aux58432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58432 (by decide)]
  rfl

theorem aux58433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58433 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58433 (by decide)]
  rfl

theorem aux58434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58434 (by decide)]
  rfl

theorem aux58435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58435 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58435 (by decide)]
  rfl

theorem aux58436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58436 (by decide)]
  rfl

theorem aux58437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58437 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58437 (by decide)]
  rfl

theorem aux58438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58438 (by decide)]
  rfl

theorem aux58439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58439 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58439 (by decide)]
  rfl

theorem aux58440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58440 (by decide)]
  rfl

theorem aux58441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58441 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58441 (by decide)]
  rfl

theorem aux58442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58442 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58442 (by decide)]
  rfl

theorem aux58443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58443 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58443 (by decide)]
  rfl

theorem aux58444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58444 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58444 (by decide)]
  rfl

theorem aux58445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58445 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58445 (by decide)]
  rfl

theorem aux58446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58446 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58446 (by decide)]
  rfl

theorem aux58447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58447 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58447 (by decide)]
  rfl

theorem aux58448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58448 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58448 (by decide)]
  rfl

theorem aux58449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58449 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58449 (by decide)]
  rfl

theorem aux58450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58450 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58450 (by decide)]
  rfl

theorem aux58451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58451 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58451 (by decide)]
  rfl

theorem aux58452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58452 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58452 (by decide)]
  rfl

theorem aux58453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58453 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58453 (by decide)]
  rfl

theorem aux58454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58454 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58454 (by decide)]
  rfl

theorem aux58455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58455 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58455 (by decide)]
  rfl

theorem aux58456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58456 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58456 (by decide)]
  rfl

theorem aux58457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58457 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58457 (by decide)]
  rfl

theorem aux58458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58458 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 3]) pair_41 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58458 (by decide)]
  rfl

theorem aux58665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58665 (by decide)]
  rfl

theorem aux58666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58666 (by decide)]
  rfl

theorem aux58667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58667 (by decide)]
  rfl

theorem aux58668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58668 (by decide)]
  rfl

theorem aux58669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58669 (by decide)]
  rfl

theorem aux58670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58670 (by decide)]
  rfl

theorem aux58671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58671 (by decide)]
  rfl

theorem aux58672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58672 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58672 (by decide)]
  rfl

theorem aux58673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58673 (by decide)]
  rfl

theorem aux58674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58674 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58674 (by decide)]
  rfl

theorem aux58675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58675 (by decide)]
  rfl

theorem aux58676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58676 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58676 (by decide)]
  rfl

theorem aux58677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58677 (by decide)]
  rfl

theorem aux58678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58678 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58678 (by decide)]
  rfl

theorem aux58679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58679 (by decide)]
  rfl

theorem aux58680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58680 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58680 (by decide)]
  rfl

theorem aux58681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58681 (by decide)]
  rfl

theorem aux58682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58682 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58682 (by decide)]
  rfl

theorem aux58683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58683 (by decide)]
  rfl

theorem aux58684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58684 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58684 (by decide)]
  rfl

theorem aux58685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58685 (by decide)]
  rfl

theorem aux58686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58686 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58686 (by decide)]
  rfl

theorem aux58687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58687 (by decide)]
  rfl

theorem aux58688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58688 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58688 (by decide)]
  rfl

theorem aux58689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58689 (by decide)]
  rfl

theorem aux58690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58690 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58690 (by decide)]
  rfl

theorem aux58691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58691 (by decide)]
  rfl

theorem aux58692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58692 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58692 (by decide)]
  rfl

theorem aux58693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58693 (by decide)]
  rfl

theorem aux58694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58694 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58694 (by decide)]
  rfl

theorem aux58695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58695 (by decide)]
  rfl

theorem aux58696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58696 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58696 (by decide)]
  rfl

theorem aux58697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58697 (by decide)]
  rfl

theorem aux58698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58698 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58698 (by decide)]
  rfl

theorem aux58699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58699 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58699 (by decide)]
  rfl

theorem aux58700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58700 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58700 (by decide)]
  rfl

theorem aux58701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58701 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58701 (by decide)]
  rfl

theorem aux58702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58702 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58702 (by decide)]
  rfl

theorem aux58703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58703 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58703 (by decide)]
  rfl

theorem aux58704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58704 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58704 (by decide)]
  rfl

theorem aux58705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58705 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58705 (by decide)]
  rfl

theorem aux58706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58706 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58706 (by decide)]
  rfl

theorem aux58707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58707 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t B (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58707 (by decide)]
  rfl

theorem aux58708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58708 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t A (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58708 (by decide)]
  rfl

theorem aux58709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58709 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179728) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58709 (by decide)]
  rfl

theorem aux58710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58710 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1179728) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58710 (by decide)]
  rfl

theorem aux58711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58711 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58711 (by decide)]
  rfl

theorem aux58712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58712 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1052752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58712 (by decide)]
  rfl

theorem aux58713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58713 (by decide)]
  rfl

theorem aux58714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 1048656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58714 (by decide)]
  rfl

theorem aux58715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58715 (by decide)]
  rfl

theorem aux58716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 135248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58716 (by decide)]
  rfl

theorem aux58717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58717 (by decide)]
  rfl

theorem aux58718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58718 (by decide)]
  rfl

theorem aux58719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58719 (by decide)]
  rfl

theorem aux58720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_42 (PairedIndex.edgeSet 4176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58720 (by decide)]
  rfl

theorem aux58782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58782 (by decide)]
  rfl

theorem aux58784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58784 (by decide)]
  rfl

theorem aux58786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58786 (by decide)]
  rfl

theorem aux58788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58788 (by decide)]
  rfl

theorem aux58790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58790 (by decide)]
  rfl

theorem aux58792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58792 (by decide)]
  rfl

theorem aux58794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58794 (by decide)]
  rfl

theorem aux58796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58796 (by decide)]
  rfl

theorem aux58798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58798 (by decide)]
  rfl

theorem aux58800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58800 (by decide)]
  rfl

theorem aux58802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58802 (by decide)]
  rfl

theorem aux58804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58804 (by decide)]
  rfl

theorem aux58806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58806 (by decide)]
  rfl

theorem aux58808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58808 (by decide)]
  rfl

theorem aux58810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58810 (by decide)]
  rfl

theorem aux58812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58812 (by decide)]
  rfl

theorem aux58814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58814 (by decide)]
  rfl

theorem aux58816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58816 (by decide)]
  rfl

theorem aux58818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58818 (by decide)]
  rfl

theorem aux58820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58820 (by decide)]
  rfl

theorem aux58822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58822 (by decide)]
  rfl

theorem aux58824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58824 (by decide)]
  rfl

theorem aux58826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58826 (by decide)]
  rfl

theorem aux58828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58828 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58828 (by decide)]
  rfl

theorem aux58830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58830 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58830 (by decide)]
  rfl

theorem aux58832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58832 (by decide)]
  rfl

theorem aux58834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58834 (by decide)]
  rfl

theorem aux58836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 58836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 2, 4]) pair_53 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 58836 (by decide)]
  rfl

theorem aux59281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59281 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59281 (by decide)]
  rfl

theorem aux59282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59282 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59282 (by decide)]
  rfl

theorem aux59283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59283 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59283 (by decide)]
  rfl

theorem aux59284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59284 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59284 (by decide)]
  rfl

theorem aux59285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59285 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59285 (by decide)]
  rfl

theorem aux59286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59286 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59286 (by decide)]
  rfl

theorem aux59287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59287 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59287 (by decide)]
  rfl

theorem aux59288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59288 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59288 (by decide)]
  rfl

theorem aux59289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59289 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59289 (by decide)]
  rfl

theorem aux59290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59290 (by decide)]
  rfl

theorem aux59291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59291 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59291 (by decide)]
  rfl

theorem aux59292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59292 (by decide)]
  rfl

theorem aux59293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59293 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59293 (by decide)]
  rfl

theorem aux59294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59294 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59294 (by decide)]
  rfl

theorem aux59295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59295 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59295 (by decide)]
  rfl

theorem aux59296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59296 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59296 (by decide)]
  rfl

theorem aux59297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59297 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59297 (by decide)]
  rfl

theorem aux59298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59298 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t A (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59298 (by decide)]
  rfl

theorem aux59299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59299 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59299 (by decide)]
  rfl

theorem aux59300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59300 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59300 (by decide)]
  rfl

theorem aux59301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59301 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59301 (by decide)]
  rfl

theorem aux59302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59302 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59302 (by decide)]
  rfl

theorem aux59303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59303 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59303 (by decide)]
  rfl

theorem aux59304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59304 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_14 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59304 (by decide)]
  rfl

theorem aux59305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59305 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59305 (by decide)]
  rfl

theorem aux59306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59306 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59306 (by decide)]
  rfl

theorem aux59307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59307 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59307 (by decide)]
  rfl

theorem aux59308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59308 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59308 (by decide)]
  rfl

theorem aux59309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59309 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59309 (by decide)]
  rfl

theorem aux59310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59310 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59310 (by decide)]
  rfl

theorem aux59311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59311 (by decide)]
  rfl

theorem aux59312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59312 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59312 (by decide)]
  rfl

theorem aux59313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59313 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59313 (by decide)]
  rfl

theorem aux59314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59314 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59314 (by decide)]
  rfl

theorem aux59315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59315 (by decide)]
  rfl

theorem aux59316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59316 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59316 (by decide)]
  rfl

theorem aux59317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59317 (by decide)]
  rfl

theorem aux59318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59318 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59318 (by decide)]
  rfl

theorem aux59319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59319 (by decide)]
  rfl

theorem aux59320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59320 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59320 (by decide)]
  rfl

theorem aux59321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59321 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t B (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59321 (by decide)]
  rfl

theorem aux59322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59322 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t A (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59322 (by decide)]
  rfl

theorem aux59323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59323 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59323 (by decide)]
  rfl

theorem aux59324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59324 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59324 (by decide)]
  rfl

theorem aux59325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59325 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59325 (by decide)]
  rfl

theorem aux59326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59326 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59326 (by decide)]
  rfl

theorem aux59327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59327 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59327 (by decide)]
  rfl

theorem aux59328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59328 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_1 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59328 (by decide)]
  rfl

theorem aux59329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59329 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59329 (by decide)]
  rfl

theorem aux59330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59330 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59330 (by decide)]
  rfl

theorem aux59331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59331 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59331 (by decide)]
  rfl

theorem aux59332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59332 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59332 (by decide)]
  rfl

theorem aux59333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59333 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59333 (by decide)]
  rfl

theorem aux59334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59334 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59334 (by decide)]
  rfl

theorem aux59335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59335 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59335 (by decide)]
  rfl

theorem aux59336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59336 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59336 (by decide)]
  rfl

theorem aux59337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59337 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59337 (by decide)]
  rfl

theorem aux59338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59338 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59338 (by decide)]
  rfl

theorem aux59339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59339 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59339 (by decide)]
  rfl

theorem aux59340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59340 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59340 (by decide)]
  rfl

theorem aux59341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59341 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59341 (by decide)]
  rfl

theorem aux59342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59342 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59342 (by decide)]
  rfl

theorem aux59343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59343 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59343 (by decide)]
  rfl

theorem aux59344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59344 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59344 (by decide)]
  rfl

theorem aux59345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59345 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59345 (by decide)]
  rfl

theorem aux59346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59346 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59346 (by decide)]
  rfl

theorem aux59347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59347 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59347 (by decide)]
  rfl

theorem aux59348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59348 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59348 (by decide)]
  rfl

theorem aux59349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59349 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59349 (by decide)]
  rfl

theorem aux59350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59350 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59350 (by decide)]
  rfl

theorem aux59351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59351 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59351 (by decide)]
  rfl

theorem aux59352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59352 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59352 (by decide)]
  rfl

theorem aux59353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59353 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59353 (by decide)]
  rfl

theorem aux59354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59354 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59354 (by decide)]
  rfl

theorem aux59355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59355 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59355 (by decide)]
  rfl

theorem aux59356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59356 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59356 (by decide)]
  rfl

theorem aux59357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59357 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59357 (by decide)]
  rfl

theorem aux59358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59358 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59358 (by decide)]
  rfl

theorem aux59359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59359 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59359 (by decide)]
  rfl

theorem aux59360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59360 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59360 (by decide)]
  rfl

theorem aux59361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59361 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59361 (by decide)]
  rfl

theorem aux59362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59362 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59362 (by decide)]
  rfl

theorem aux59363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59363 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59363 (by decide)]
  rfl

theorem aux59364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59364 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59364 (by decide)]
  rfl

theorem aux59365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59365 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59365 (by decide)]
  rfl

theorem aux59366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59366 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59366 (by decide)]
  rfl

theorem aux59367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59367 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59367 (by decide)]
  rfl

theorem aux59368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59368 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59368 (by decide)]
  rfl

theorem aux59369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59369 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59369 (by decide)]
  rfl

theorem aux59370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59370 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59370 (by decide)]
  rfl

theorem aux59371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59371 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59371 (by decide)]
  rfl

theorem aux59372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59372 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59372 (by decide)]
  rfl

theorem aux59373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59373 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59373 (by decide)]
  rfl

theorem aux59374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59374 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59374 (by decide)]
  rfl

theorem aux59375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59375 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59375 (by decide)]
  rfl

theorem aux59376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59376 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59376 (by decide)]
  rfl

theorem aux59377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59377 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59377 (by decide)]
  rfl

theorem aux59378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59378 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59378 (by decide)]
  rfl

theorem aux59379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59379 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59379 (by decide)]
  rfl

theorem aux59380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59380 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59380 (by decide)]
  rfl

theorem aux59381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59381 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59381 (by decide)]
  rfl

theorem aux59382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59382 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59382 (by decide)]
  rfl

theorem aux59383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59383 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59383 (by decide)]
  rfl

theorem aux59384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59384 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 2]) pair_40 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59384 (by decide)]
  rfl

theorem aux59413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59413 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59413 (by decide)]
  rfl

theorem aux59414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59414 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59414 (by decide)]
  rfl

theorem aux59415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59415 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59415 (by decide)]
  rfl

theorem aux59416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59416 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59416 (by decide)]
  rfl

theorem aux59417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59417 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59417 (by decide)]
  rfl

theorem aux59418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59418 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59418 (by decide)]
  rfl

theorem aux59419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59419 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59419 (by decide)]
  rfl

theorem aux59420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59420 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59420 (by decide)]
  rfl

theorem aux59421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59421 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59421 (by decide)]
  rfl

theorem aux59422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59422 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59422 (by decide)]
  rfl

theorem aux59423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59423 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59423 (by decide)]
  rfl

theorem aux59424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59424 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59424 (by decide)]
  rfl

theorem aux59425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59425 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59425 (by decide)]
  rfl

theorem aux59426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59426 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59426 (by decide)]
  rfl

theorem aux59427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59427 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59427 (by decide)]
  rfl

theorem aux59428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59428 (by decide)]
  rfl

theorem aux59429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59429 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59429 (by decide)]
  rfl

theorem aux59430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59430 (by decide)]
  rfl

theorem aux59431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59431 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59431 (by decide)]
  rfl

theorem aux59432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59432 (by decide)]
  rfl

theorem aux59433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59433 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59433 (by decide)]
  rfl

theorem aux59434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59434 (by decide)]
  rfl

theorem aux59435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59435 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59435 (by decide)]
  rfl

theorem aux59436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59436 (by decide)]
  rfl

theorem aux59437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59437 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59437 (by decide)]
  rfl

theorem aux59438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59438 (by decide)]
  rfl

theorem aux59439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59439 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59439 (by decide)]
  rfl

theorem aux59440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59440 (by decide)]
  rfl

theorem aux59441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59441 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59441 (by decide)]
  rfl

theorem aux59442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59442 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59442 (by decide)]
  rfl

theorem aux59443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59443 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59443 (by decide)]
  rfl

theorem aux59444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59444 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59444 (by decide)]
  rfl

theorem aux59445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59445 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59445 (by decide)]
  rfl

theorem aux59446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59446 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59446 (by decide)]
  rfl

theorem aux59447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59447 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59447 (by decide)]
  rfl

theorem aux59448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59448 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59448 (by decide)]
  rfl

theorem aux59449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59449 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59449 (by decide)]
  rfl

theorem aux59450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59450 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59450 (by decide)]
  rfl

theorem aux59451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59451 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59451 (by decide)]
  rfl

theorem aux59452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59452 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59452 (by decide)]
  rfl

theorem aux59453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59453 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59453 (by decide)]
  rfl

theorem aux59454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59454 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59454 (by decide)]
  rfl

theorem aux59455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59455 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59455 (by decide)]
  rfl

theorem aux59456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59456 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59456 (by decide)]
  rfl

theorem aux59457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59457 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59457 (by decide)]
  rfl

theorem aux59458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59458 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59458 (by decide)]
  rfl

theorem aux59459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59459 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59459 (by decide)]
  rfl

theorem aux59460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59460 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59460 (by decide)]
  rfl

theorem aux59461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59461 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59461 (by decide)]
  rfl

theorem aux59462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59462 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59462 (by decide)]
  rfl

theorem aux59463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59463 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59463 (by decide)]
  rfl

theorem aux59464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59464 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59464 (by decide)]
  rfl

theorem aux59465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59465 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59465 (by decide)]
  rfl

theorem aux59466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59466 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59466 (by decide)]
  rfl

theorem aux59467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59467 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59467 (by decide)]
  rfl

theorem aux59468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59468 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59468 (by decide)]
  rfl

theorem aux59469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59469 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59469 (by decide)]
  rfl

theorem aux59470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59470 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59470 (by decide)]
  rfl

theorem aux59471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59471 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59471 (by decide)]
  rfl

theorem aux59472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59472 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59472 (by decide)]
  rfl

theorem aux59473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59473 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59473 (by decide)]
  rfl

theorem aux59474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59474 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59474 (by decide)]
  rfl

theorem aux59475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59475 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59475 (by decide)]
  rfl

theorem aux59476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59476 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59476 (by decide)]
  rfl

theorem aux59477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59477 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59477 (by decide)]
  rfl

theorem aux59478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59478 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59478 (by decide)]
  rfl

theorem aux59479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59479 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59479 (by decide)]
  rfl

theorem aux59480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59480 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59480 (by decide)]
  rfl

theorem aux59481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59481 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59481 (by decide)]
  rfl

theorem aux59482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59482 (by decide)]
  rfl

theorem aux59483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59483 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59483 (by decide)]
  rfl

theorem aux59484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59484 (by decide)]
  rfl

theorem aux59485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59485 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59485 (by decide)]
  rfl

theorem aux59486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59486 (by decide)]
  rfl

theorem aux59487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59487 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59487 (by decide)]
  rfl

theorem aux59488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59488 (by decide)]
  rfl

theorem aux59489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59489 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59489 (by decide)]
  rfl

theorem aux59490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59490 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59490 (by decide)]
  rfl

theorem aux59491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59491 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59491 (by decide)]
  rfl

theorem aux59492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59492 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59492 (by decide)]
  rfl

theorem aux59493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59493 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59493 (by decide)]
  rfl

theorem aux59494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59494 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59494 (by decide)]
  rfl

theorem aux59495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59495 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59495 (by decide)]
  rfl

theorem aux59496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59496 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59496 (by decide)]
  rfl

theorem aux59497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59497 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59497 (by decide)]
  rfl

theorem aux59498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59498 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59498 (by decide)]
  rfl

theorem aux59499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59499 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59499 (by decide)]
  rfl

theorem aux59500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59500 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59500 (by decide)]
  rfl

theorem aux59501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59501 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59501 (by decide)]
  rfl

theorem aux59502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59502 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59502 (by decide)]
  rfl

theorem aux59503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59503 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59503 (by decide)]
  rfl

theorem aux59504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59504 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59504 (by decide)]
  rfl

theorem aux59505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59505 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59505 (by decide)]
  rfl

theorem aux59506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59506 (by decide)]
  rfl

theorem aux59507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59507 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59507 (by decide)]
  rfl

theorem aux59508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59508 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59508 (by decide)]
  rfl

theorem aux59509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59509 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59509 (by decide)]
  rfl

theorem aux59510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59510 (by decide)]
  rfl

theorem aux59511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59511 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59511 (by decide)]
  rfl

theorem aux59512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59512 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59512 (by decide)]
  rfl

theorem aux59513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59513 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59513 (by decide)]
  rfl

theorem aux59514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59514 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59514 (by decide)]
  rfl

theorem aux59515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59515 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59515 (by decide)]
  rfl

theorem aux59516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59516 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59516 (by decide)]
  rfl

theorem aux59517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59517 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59517 (by decide)]
  rfl

theorem aux59518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59518 (by decide)]
  rfl

theorem aux59519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59519 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59519 (by decide)]
  rfl

theorem aux59520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59520 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59520 (by decide)]
  rfl

theorem aux59521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59521 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59521 (by decide)]
  rfl

theorem aux59522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59522 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59522 (by decide)]
  rfl

theorem aux59523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59523 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59523 (by decide)]
  rfl

theorem aux59524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59524 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59524 (by decide)]
  rfl

theorem aux59525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59525 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59525 (by decide)]
  rfl

theorem aux59526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59526 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59526 (by decide)]
  rfl

theorem aux59527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59527 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59527 (by decide)]
  rfl

theorem aux59528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59528 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59528 (by decide)]
  rfl

theorem aux59529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59529 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59529 (by decide)]
  rfl

theorem aux59530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59530 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59530 (by decide)]
  rfl

theorem aux59531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59531 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59531 (by decide)]
  rfl

theorem aux59532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59532 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59532 (by decide)]
  rfl

theorem aux59533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59533 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59533 (by decide)]
  rfl

theorem aux59534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59534 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59534 (by decide)]
  rfl

theorem aux59535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59535 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59535 (by decide)]
  rfl

theorem aux59536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59536 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59536 (by decide)]
  rfl

theorem aux59537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59537 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59537 (by decide)]
  rfl

theorem aux59538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59538 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59538 (by decide)]
  rfl

theorem aux59539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59539 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59539 (by decide)]
  rfl

theorem aux59540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59540 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59540 (by decide)]
  rfl

theorem aux59541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59541 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59541 (by decide)]
  rfl

theorem aux59542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59542 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59542 (by decide)]
  rfl

theorem aux59543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59543 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59543 (by decide)]
  rfl

theorem aux59544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59544 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59544 (by decide)]
  rfl

theorem aux59545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59545 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59545 (by decide)]
  rfl

theorem aux59546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59546 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59546 (by decide)]
  rfl

theorem aux59547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59547 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59547 (by decide)]
  rfl

theorem aux59548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59548 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59548 (by decide)]
  rfl

theorem aux59549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59549 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59549 (by decide)]
  rfl

theorem aux59550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59550 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59550 (by decide)]
  rfl

theorem aux59551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59551 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59551 (by decide)]
  rfl

theorem aux59552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59552 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59552 (by decide)]
  rfl

theorem aux59553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59553 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59553 (by decide)]
  rfl

theorem aux59554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59554 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59554 (by decide)]
  rfl

theorem aux59555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59555 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59555 (by decide)]
  rfl

theorem aux59556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59556 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59556 (by decide)]
  rfl

theorem aux59557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59557 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59557 (by decide)]
  rfl

theorem aux59558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59558 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59558 (by decide)]
  rfl

theorem aux59559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59559 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59559 (by decide)]
  rfl

theorem aux59560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59560 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59560 (by decide)]
  rfl

theorem aux59561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59561 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59561 (by decide)]
  rfl

theorem aux59562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59562 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59562 (by decide)]
  rfl

theorem aux59563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59563 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59563 (by decide)]
  rfl

theorem aux59564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59564 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59564 (by decide)]
  rfl

theorem aux59565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59565 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59565 (by decide)]
  rfl

theorem aux59566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59566 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59566 (by decide)]
  rfl

theorem aux59567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59567 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59567 (by decide)]
  rfl

theorem aux59568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59568 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59568 (by decide)]
  rfl

theorem aux59569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59569 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59569 (by decide)]
  rfl

theorem aux59570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59570 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59570 (by decide)]
  rfl

theorem aux59571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59571 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59571 (by decide)]
  rfl

theorem aux59572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59572 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59572 (by decide)]
  rfl

theorem aux59573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59573 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59573 (by decide)]
  rfl

theorem aux59574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59574 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59574 (by decide)]
  rfl

theorem aux59575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59575 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59575 (by decide)]
  rfl

theorem aux59576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59576 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59576 (by decide)]
  rfl

theorem aux59577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59577 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59577 (by decide)]
  rfl

theorem aux59578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59578 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59578 (by decide)]
  rfl

theorem aux59579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59579 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59579 (by decide)]
  rfl

theorem aux59580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59580 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59580 (by decide)]
  rfl

theorem aux59581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59581 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59581 (by decide)]
  rfl

theorem aux59582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59582 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59582 (by decide)]
  rfl

theorem aux59583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59583 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59583 (by decide)]
  rfl

theorem aux59584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59584 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59584 (by decide)]
  rfl

theorem aux59585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59585 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59585 (by decide)]
  rfl

theorem aux59586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59586 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59586 (by decide)]
  rfl

theorem aux59587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59587 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59587 (by decide)]
  rfl

theorem aux59588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59588 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59588 (by decide)]
  rfl

theorem aux59589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59589 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59589 (by decide)]
  rfl

theorem aux59590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59590 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59590 (by decide)]
  rfl

theorem aux59591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59591 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59591 (by decide)]
  rfl

theorem aux59592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59592 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59592 (by decide)]
  rfl

theorem aux59593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59593 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59593 (by decide)]
  rfl

theorem aux59594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59594 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59594 (by decide)]
  rfl

theorem aux59595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59595 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59595 (by decide)]
  rfl

theorem aux59596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59596 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59596 (by decide)]
  rfl

theorem aux59597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59597 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59597 (by decide)]
  rfl

theorem aux59598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59598 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59598 (by decide)]
  rfl

theorem aux59599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59599 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59599 (by decide)]
  rfl

theorem aux59600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59600 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59600 (by decide)]
  rfl

theorem aux59601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59601 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59601 (by decide)]
  rfl

theorem aux59602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59602 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59602 (by decide)]
  rfl

theorem aux59603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59603 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59603 (by decide)]
  rfl

theorem aux59604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59604 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59604 (by decide)]
  rfl

theorem aux59605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59605 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59605 (by decide)]
  rfl

theorem aux59606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59606 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59606 (by decide)]
  rfl

theorem aux59607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59607 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59607 (by decide)]
  rfl

theorem aux59608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59608 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_10 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59608 (by decide)]
  rfl

theorem aux59761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59761 (by decide)]
  rfl

theorem aux59762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59762 (by decide)]
  rfl

theorem aux59763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59763 (by decide)]
  rfl

theorem aux59764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59764 (by decide)]
  rfl

theorem aux59765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59765 (by decide)]
  rfl

theorem aux59766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59766 (by decide)]
  rfl

theorem aux59767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59767 (by decide)]
  rfl

theorem aux59768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59768 (by decide)]
  rfl

theorem aux59769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59769 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59769 (by decide)]
  rfl

theorem aux59770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59770 (by decide)]
  rfl

theorem aux59771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59771 (by decide)]
  rfl

theorem aux59772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59772 (by decide)]
  rfl

theorem aux59773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59773 (by decide)]
  rfl

theorem aux59774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59774 (by decide)]
  rfl

theorem aux59775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59775 (by decide)]
  rfl

theorem aux59776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59776 (by decide)]
  rfl

theorem aux59777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59777 (by decide)]
  rfl

theorem aux59778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59778 (by decide)]
  rfl

theorem aux59779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59779 (by decide)]
  rfl

theorem aux59780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59780 (by decide)]
  rfl

theorem aux59781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59781 (by decide)]
  rfl

theorem aux59782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59782 (by decide)]
  rfl

theorem aux59783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59783 (by decide)]
  rfl

theorem aux59784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59784 (by decide)]
  rfl

theorem aux59785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59785 (by decide)]
  rfl

theorem aux59786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59786 (by decide)]
  rfl

theorem aux59787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59787 (by decide)]
  rfl

theorem aux59788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59788 (by decide)]
  rfl

theorem aux59789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59789 (by decide)]
  rfl

theorem aux59790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59790 (by decide)]
  rfl

theorem aux59791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59791 (by decide)]
  rfl

theorem aux59792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59792 (by decide)]
  rfl

theorem aux59793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59793 (by decide)]
  rfl

theorem aux59794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59794 (by decide)]
  rfl

theorem aux59795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59795 (by decide)]
  rfl

theorem aux59796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59796 (by decide)]
  rfl

theorem aux59797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59797 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59797 (by decide)]
  rfl

theorem aux59798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59798 (by decide)]
  rfl

theorem aux59799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59799 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59799 (by decide)]
  rfl

theorem aux59800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59800 (by decide)]
  rfl

theorem aux59801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59801 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59801 (by decide)]
  rfl

theorem aux59802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59802 (by decide)]
  rfl

theorem aux59803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59803 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59803 (by decide)]
  rfl

theorem aux59804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59804 (by decide)]
  rfl

theorem aux59805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59805 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59805 (by decide)]
  rfl

theorem aux59806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59806 (by decide)]
  rfl

theorem aux59807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59807 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59807 (by decide)]
  rfl

theorem aux59808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59808 (by decide)]
  rfl

theorem aux59809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59809 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59809 (by decide)]
  rfl

theorem aux59810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59810 (by decide)]
  rfl

theorem aux59811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59811 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59811 (by decide)]
  rfl

theorem aux59812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59812 (by decide)]
  rfl

theorem aux59813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59813 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59813 (by decide)]
  rfl

theorem aux59814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59814 (by decide)]
  rfl

theorem aux59815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59815 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59815 (by decide)]
  rfl

theorem aux59816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59816 (by decide)]
  rfl

theorem aux59817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59817 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59817 (by decide)]
  rfl

theorem aux59818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59818 (by decide)]
  rfl

theorem aux59819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59819 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59819 (by decide)]
  rfl

theorem aux59820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59820 (by decide)]
  rfl

theorem aux59821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59821 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59821 (by decide)]
  rfl

theorem aux59822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59822 (by decide)]
  rfl

theorem aux59823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59823 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59823 (by decide)]
  rfl

theorem aux59824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59824 (by decide)]
  rfl

theorem aux59825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59825 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59825 (by decide)]
  rfl

theorem aux59826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59826 (by decide)]
  rfl

theorem aux59827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59827 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59827 (by decide)]
  rfl

theorem aux59828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59828 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59828 (by decide)]
  rfl

theorem aux59829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59829 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59829 (by decide)]
  rfl

theorem aux59830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59830 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59830 (by decide)]
  rfl

theorem aux59831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59831 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59831 (by decide)]
  rfl

theorem aux59832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59832 (by decide)]
  rfl

theorem aux59833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59833 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59833 (by decide)]
  rfl

theorem aux59834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59834 (by decide)]
  rfl

theorem aux59835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59835 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59835 (by decide)]
  rfl

theorem aux59836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59836 (by decide)]
  rfl

theorem aux59837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59837 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59837 (by decide)]
  rfl

theorem aux59838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59838 (by decide)]
  rfl

theorem aux59839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59839 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59839 (by decide)]
  rfl

theorem aux59840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59840 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59840 (by decide)]
  rfl

theorem aux59841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59841 (by decide)]
  rfl

theorem aux59842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59842 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59842 (by decide)]
  rfl

theorem aux59843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59843 (by decide)]
  rfl

theorem aux59844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59844 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59844 (by decide)]
  rfl

theorem aux59845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59845 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59845 (by decide)]
  rfl

theorem aux59846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59846 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59846 (by decide)]
  rfl

theorem aux59847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59847 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59847 (by decide)]
  rfl

theorem aux59848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59848 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59848 (by decide)]
  rfl

theorem aux59849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59849 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59849 (by decide)]
  rfl

theorem aux59850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59850 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59850 (by decide)]
  rfl

theorem aux59851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59851 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59851 (by decide)]
  rfl

theorem aux59852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59852 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59852 (by decide)]
  rfl

theorem aux59853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59853 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59853 (by decide)]
  rfl

theorem aux59854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59854 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59854 (by decide)]
  rfl

theorem aux59855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59855 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59855 (by decide)]
  rfl

theorem aux59856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59856 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59856 (by decide)]
  rfl

theorem aux59857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59857 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59857 (by decide)]
  rfl

theorem aux59858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59858 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_41 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59858 (by decide)]
  rfl

theorem aux59859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59859 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59859 (by decide)]
  rfl

theorem aux59860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59860 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59860 (by decide)]
  rfl

theorem aux59861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59861 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59861 (by decide)]
  rfl

theorem aux59862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59862 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59862 (by decide)]
  rfl

theorem aux59863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59863 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59863 (by decide)]
  rfl

theorem aux59864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59864 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59864 (by decide)]
  rfl

theorem aux59865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59865 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59865 (by decide)]
  rfl

theorem aux59866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59866 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59866 (by decide)]
  rfl

theorem aux59867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59867 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59867 (by decide)]
  rfl

theorem aux59868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59868 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59868 (by decide)]
  rfl

theorem aux59869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59869 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59869 (by decide)]
  rfl

theorem aux59870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59870 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59870 (by decide)]
  rfl

theorem aux59871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59871 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59871 (by decide)]
  rfl

theorem aux59872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59872 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59872 (by decide)]
  rfl

theorem aux59873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59873 (by decide)]
  rfl

theorem aux59874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59874 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59874 (by decide)]
  rfl

theorem aux59875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59875 (by decide)]
  rfl

theorem aux59876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59876 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59876 (by decide)]
  rfl

theorem aux59877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59877 (by decide)]
  rfl

theorem aux59878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59878 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59878 (by decide)]
  rfl

theorem aux59879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59879 (by decide)]
  rfl

theorem aux59880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59880 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59880 (by decide)]
  rfl

theorem aux59881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59881 (by decide)]
  rfl

theorem aux59882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59882 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59882 (by decide)]
  rfl

theorem aux59883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59883 (by decide)]
  rfl

theorem aux59884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59884 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59884 (by decide)]
  rfl

theorem aux59885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59885 (by decide)]
  rfl

theorem aux59886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59886 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59886 (by decide)]
  rfl

theorem aux59887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59887 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59887 (by decide)]
  rfl

theorem aux59888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59888 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59888 (by decide)]
  rfl

theorem aux59889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59889 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59889 (by decide)]
  rfl

theorem aux59890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59890 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t A (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59890 (by decide)]
  rfl

theorem aux59891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59891 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59891 (by decide)]
  rfl

theorem aux59892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59892 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59892 (by decide)]
  rfl

theorem aux59893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59893 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59893 (by decide)]
  rfl

theorem aux59894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59894 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59894 (by decide)]
  rfl

theorem aux59895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59895 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59895 (by decide)]
  rfl

theorem aux59896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59896 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59896 (by decide)]
  rfl

theorem aux59897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59897 (by decide)]
  rfl

theorem aux59898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59898 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59898 (by decide)]
  rfl

theorem aux59899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59899 (by decide)]
  rfl

theorem aux59900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59900 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59900 (by decide)]
  rfl

theorem aux59901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59901 (by decide)]
  rfl

theorem aux59902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59902 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59902 (by decide)]
  rfl

theorem aux59903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59903 (by decide)]
  rfl

theorem aux59904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59904 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59904 (by decide)]
  rfl

theorem aux59905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59905 (by decide)]
  rfl

theorem aux59906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59906 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59906 (by decide)]
  rfl

theorem aux59907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59907 (by decide)]
  rfl

theorem aux59908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59908 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59908 (by decide)]
  rfl

theorem aux59909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59909 (by decide)]
  rfl

theorem aux59910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59910 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59910 (by decide)]
  rfl

theorem aux59911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59911 (by decide)]
  rfl

theorem aux59912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59912 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59912 (by decide)]
  rfl

theorem aux59913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59913 (by decide)]
  rfl

theorem aux59914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59914 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 3]) pair_14 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59914 (by decide)]
  rfl

theorem aux59996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59996 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59996 (by decide)]
  rfl

theorem aux59998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 59998 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 59998 (by decide)]
  rfl

theorem aux60000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60000 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60000 (by decide)]
  rfl

theorem aux60002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60002 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60002 (by decide)]
  rfl

theorem aux60004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60004 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60004 (by decide)]
  rfl

theorem aux60006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60006 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60006 (by decide)]
  rfl

theorem aux60008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60008 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60008 (by decide)]
  rfl

theorem aux60010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60010 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60010 (by decide)]
  rfl

theorem aux60012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60012 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60012 (by decide)]
  rfl

theorem aux60014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60014 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60014 (by decide)]
  rfl

theorem aux60016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60016 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60016 (by decide)]
  rfl

theorem aux60018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60018 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60018 (by decide)]
  rfl

theorem aux60020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60020 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60020 (by decide)]
  rfl

theorem aux60022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60022 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60022 (by decide)]
  rfl

theorem aux60024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60024 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60024 (by decide)]
  rfl

theorem aux60026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60026 (by decide)]
  rfl

theorem aux60028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60028 (by decide)]
  rfl

theorem aux60030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60030 (by decide)]
  rfl

theorem aux60032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60032 (by decide)]
  rfl

theorem aux60034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60034 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60034 (by decide)]
  rfl

theorem aux60036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60036 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60036 (by decide)]
  rfl

theorem aux60038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60038 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60038 (by decide)]
  rfl

theorem aux60040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60040 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60040 (by decide)]
  rfl

theorem aux60042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60042 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60042 (by decide)]
  rfl

theorem aux60044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60044 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60044 (by decide)]
  rfl

theorem aux60046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60046 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60046 (by decide)]
  rfl

theorem aux60048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60048 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60048 (by decide)]
  rfl

theorem aux60050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60050 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60050 (by decide)]
  rfl

theorem aux60052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60052 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60052 (by decide)]
  rfl

theorem aux60054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60054 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60054 (by decide)]
  rfl

theorem aux60056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60056 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60056 (by decide)]
  rfl

theorem aux60058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60058 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60058 (by decide)]
  rfl

theorem aux60060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60060 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60060 (by decide)]
  rfl

theorem aux60062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60062 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60062 (by decide)]
  rfl

theorem aux60064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60064 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60064 (by decide)]
  rfl

theorem aux60066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60066 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60066 (by decide)]
  rfl

theorem aux60068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60068 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60068 (by decide)]
  rfl

theorem aux60070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60070 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60070 (by decide)]
  rfl

theorem aux60072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60072 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60072 (by decide)]
  rfl

theorem aux60074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60074 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60074 (by decide)]
  rfl

theorem aux60076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60076 (by decide)]
  rfl

theorem aux60078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60078 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60078 (by decide)]
  rfl

theorem aux60080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60080 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60080 (by decide)]
  rfl

theorem aux60082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60082 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60082 (by decide)]
  rfl

theorem aux60084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60084 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60084 (by decide)]
  rfl

theorem aux60086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60086 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60086 (by decide)]
  rfl

theorem aux60088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60088 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60088 (by decide)]
  rfl

theorem aux60090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60090 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60090 (by decide)]
  rfl

theorem aux60092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60092 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_53 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60092 (by decide)]
  rfl

theorem aux60122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60122 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60122 (by decide)]
  rfl

theorem aux60124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60124 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60124 (by decide)]
  rfl

theorem aux60126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60126 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60126 (by decide)]
  rfl

theorem aux60128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60128 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60128 (by decide)]
  rfl

theorem aux60130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60130 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60130 (by decide)]
  rfl

theorem aux60132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60132 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60132 (by decide)]
  rfl

theorem aux60134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60134 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60134 (by decide)]
  rfl

theorem aux60136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60136 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60136 (by decide)]
  rfl

theorem aux60138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60138 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60138 (by decide)]
  rfl

theorem aux60140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60140 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60140 (by decide)]
  rfl

theorem aux60142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60142 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60142 (by decide)]
  rfl

theorem aux60144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60144 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60144 (by decide)]
  rfl

theorem aux60146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60146 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60146 (by decide)]
  rfl

theorem aux60148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60148 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60148 (by decide)]
  rfl

theorem aux60150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60150 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60150 (by decide)]
  rfl

theorem aux60152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60152 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60152 (by decide)]
  rfl

theorem aux60154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60154 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60154 (by decide)]
  rfl

theorem aux60156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60156 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60156 (by decide)]
  rfl

theorem aux60158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60158 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60158 (by decide)]
  rfl

theorem aux60160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60160 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60160 (by decide)]
  rfl

theorem aux60162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60162 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60162 (by decide)]
  rfl

theorem aux60164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60164 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t A (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60164 (by decide)]
  rfl

theorem aux60166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60166 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60166 (by decide)]
  rfl

theorem aux60168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60168 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60168 (by decide)]
  rfl

theorem aux60170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60170 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60170 (by decide)]
  rfl

theorem aux60172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60172 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60172 (by decide)]
  rfl

theorem aux60174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60174 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60174 (by decide)]
  rfl

theorem aux60176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60176 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_43 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60176 (by decide)]
  rfl

theorem aux60238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60238 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60238 (by decide)]
  rfl

theorem aux60240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60240 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60240 (by decide)]
  rfl

theorem aux60242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60242 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60242 (by decide)]
  rfl

theorem aux60244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60244 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60244 (by decide)]
  rfl

theorem aux60246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60246 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60246 (by decide)]
  rfl

theorem aux60248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60248 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60248 (by decide)]
  rfl

theorem aux60250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60250 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60250 (by decide)]
  rfl

theorem aux60252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60252 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60252 (by decide)]
  rfl

theorem aux60254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60254 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60254 (by decide)]
  rfl

theorem aux60256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60256 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60256 (by decide)]
  rfl

theorem aux60258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60258 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60258 (by decide)]
  rfl

theorem aux60260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60260 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60260 (by decide)]
  rfl

theorem aux60262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60262 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60262 (by decide)]
  rfl

theorem aux60264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60264 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60264 (by decide)]
  rfl

theorem aux60266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60266 (by decide)]
  rfl

theorem aux60268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60268 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60268 (by decide)]
  rfl

theorem aux60270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60270 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60270 (by decide)]
  rfl

theorem aux60272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60272 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60272 (by decide)]
  rfl

theorem aux60274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60274 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60274 (by decide)]
  rfl

theorem aux60276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60276 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60276 (by decide)]
  rfl

theorem aux60278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60278 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60278 (by decide)]
  rfl

theorem aux60280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60280 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60280 (by decide)]
  rfl

theorem aux60282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60282 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60282 (by decide)]
  rfl

theorem aux60284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60284 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60284 (by decide)]
  rfl

theorem aux60286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60286 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60286 (by decide)]
  rfl

theorem aux60288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60288 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60288 (by decide)]
  rfl

theorem aux60290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60290 (by decide)]
  rfl

theorem aux60292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 3, 4]) pair_46 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60292 (by decide)]
  rfl

theorem aux60788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60788 (by decide)]
  rfl

theorem aux60790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60790 (by decide)]
  rfl

theorem aux60792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60792 (by decide)]
  rfl

theorem aux60794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60794 (by decide)]
  rfl

theorem aux60796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60796 (by decide)]
  rfl

theorem aux60798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60798 (by decide)]
  rfl

theorem aux60800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60800 (by decide)]
  rfl

theorem aux60802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60802 (by decide)]
  rfl

theorem aux60804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60804 (by decide)]
  rfl

theorem aux60806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60806 (by decide)]
  rfl

theorem aux60808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60808 (by decide)]
  rfl

theorem aux60810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60810 (by decide)]
  rfl

theorem aux60812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60812 (by decide)]
  rfl

theorem aux60814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60814 (by decide)]
  rfl

theorem aux60816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60816 (by decide)]
  rfl

theorem aux60818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60818 (by decide)]
  rfl

theorem aux60820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60820 (by decide)]
  rfl

theorem aux60822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60822 (by decide)]
  rfl

theorem aux60824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60824 (by decide)]
  rfl

theorem aux60826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60826 (by decide)]
  rfl

theorem aux60828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60828 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60828 (by decide)]
  rfl

theorem aux60830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60830 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60830 (by decide)]
  rfl

theorem aux60832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60832 (by decide)]
  rfl

theorem aux60834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60834 (by decide)]
  rfl

theorem aux60836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60836 (by decide)]
  rfl

theorem aux60838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60838 (by decide)]
  rfl

theorem aux60840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60840 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60840 (by decide)]
  rfl

theorem aux60842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 60842 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 2]) pair_53 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 60842 (by decide)]
  rfl

theorem aux61061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61061 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61061 (by decide)]
  rfl

theorem aux61063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61063 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61063 (by decide)]
  rfl

theorem aux61065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61065 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61065 (by decide)]
  rfl

theorem aux61067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61067 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61067 (by decide)]
  rfl

theorem aux61069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61069 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61069 (by decide)]
  rfl

theorem aux61071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61071 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61071 (by decide)]
  rfl

theorem aux61073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61073 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61073 (by decide)]
  rfl

theorem aux61075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61075 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61075 (by decide)]
  rfl

theorem aux61077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61077 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61077 (by decide)]
  rfl

theorem aux61079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61079 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61079 (by decide)]
  rfl

theorem aux61081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61081 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61081 (by decide)]
  rfl

theorem aux61083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61083 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61083 (by decide)]
  rfl

theorem aux61085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61085 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61085 (by decide)]
  rfl

theorem aux61087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61087 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61087 (by decide)]
  rfl

theorem aux61089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61089 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61089 (by decide)]
  rfl

theorem aux61091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61091 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61091 (by decide)]
  rfl

theorem aux61093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61093 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61093 (by decide)]
  rfl

theorem aux61095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61095 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61095 (by decide)]
  rfl

theorem aux61097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61097 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61097 (by decide)]
  rfl

theorem aux61099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61099 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61099 (by decide)]
  rfl

theorem aux61101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61101 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61101 (by decide)]
  rfl

theorem aux61103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61103 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61103 (by decide)]
  rfl

theorem aux61105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61105 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61105 (by decide)]
  rfl

theorem aux61107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61107 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61107 (by decide)]
  rfl

theorem aux61109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61109 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61109 (by decide)]
  rfl

theorem aux61111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61111 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61111 (by decide)]
  rfl

theorem aux61113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61113 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61113 (by decide)]
  rfl

theorem aux61115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61115 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_45 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61115 (by decide)]
  rfl

theorem aux61258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61258 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61258 (by decide)]
  rfl

theorem aux61260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61260 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61260 (by decide)]
  rfl

theorem aux61262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61262 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61262 (by decide)]
  rfl

theorem aux61264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61264 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61264 (by decide)]
  rfl

theorem aux61266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61266 (by decide)]
  rfl

theorem aux61268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61268 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61268 (by decide)]
  rfl

theorem aux61270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61270 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61270 (by decide)]
  rfl

theorem aux61272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61272 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61272 (by decide)]
  rfl

theorem aux61274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61274 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61274 (by decide)]
  rfl

theorem aux61276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61276 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61276 (by decide)]
  rfl

theorem aux61278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61278 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61278 (by decide)]
  rfl

theorem aux61280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61280 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61280 (by decide)]
  rfl

theorem aux61282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61282 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61282 (by decide)]
  rfl

theorem aux61284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61284 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61284 (by decide)]
  rfl

theorem aux61286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61286 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61286 (by decide)]
  rfl

theorem aux61288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61288 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61288 (by decide)]
  rfl

theorem aux61290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61290 (by decide)]
  rfl

theorem aux61292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61292 (by decide)]
  rfl

theorem aux61294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61294 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61294 (by decide)]
  rfl

theorem aux61296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61296 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61296 (by decide)]
  rfl

theorem aux61298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61298 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61298 (by decide)]
  rfl

theorem aux61300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61300 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61300 (by decide)]
  rfl

theorem aux61302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61302 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61302 (by decide)]
  rfl

theorem aux61304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61304 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61304 (by decide)]
  rfl

theorem aux61306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61306 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61306 (by decide)]
  rfl

theorem aux61308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61308 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61308 (by decide)]
  rfl

theorem aux61310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61310 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61310 (by decide)]
  rfl

theorem aux61312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61312 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 3]) pair_46 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61312 (by decide)]
  rfl

theorem aux61658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61658 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61658 (by decide)]
  rfl

theorem aux61660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61660 (by decide)]
  rfl

theorem aux61662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61662 (by decide)]
  rfl

theorem aux61664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61664 (by decide)]
  rfl

theorem aux61666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61666 (by decide)]
  rfl

theorem aux61668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61668 (by decide)]
  rfl

theorem aux61670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61670 (by decide)]
  rfl

theorem aux61672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61672 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61672 (by decide)]
  rfl

theorem aux61674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61674 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61674 (by decide)]
  rfl

theorem aux61676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61676 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61676 (by decide)]
  rfl

theorem aux61678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61678 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61678 (by decide)]
  rfl

theorem aux61680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61680 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61680 (by decide)]
  rfl

theorem aux61682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61682 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61682 (by decide)]
  rfl

theorem aux61684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61684 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61684 (by decide)]
  rfl

theorem aux61686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61686 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61686 (by decide)]
  rfl

theorem aux61688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61688 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61688 (by decide)]
  rfl

theorem aux61690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61690 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61690 (by decide)]
  rfl

theorem aux61692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61692 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61692 (by decide)]
  rfl

theorem aux61694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61694 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61694 (by decide)]
  rfl

theorem aux61696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61696 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61696 (by decide)]
  rfl

theorem aux61698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61698 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61698 (by decide)]
  rfl

theorem aux61700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61700 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t A (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61700 (by decide)]
  rfl

theorem aux61702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61702 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61702 (by decide)]
  rfl

theorem aux61704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61704 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61704 (by decide)]
  rfl

theorem aux61706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61706 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61706 (by decide)]
  rfl

theorem aux61708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61708 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61708 (by decide)]
  rfl

theorem aux61710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61710 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61710 (by decide)]
  rfl

theorem aux61712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61712 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_43 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61712 (by decide)]
  rfl

theorem aux61713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61713 (by decide)]
  rfl

theorem aux61714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61714 (by decide)]
  rfl

theorem aux61715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61715 (by decide)]
  rfl

theorem aux61716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61716 (by decide)]
  rfl

theorem aux61717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61717 (by decide)]
  rfl

theorem aux61718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61718 (by decide)]
  rfl

theorem aux61719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61719 (by decide)]
  rfl

theorem aux61720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61720 (by decide)]
  rfl

theorem aux61721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61721 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61721 (by decide)]
  rfl

theorem aux61722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61722 (by decide)]
  rfl

theorem aux61723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61723 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61723 (by decide)]
  rfl

theorem aux61724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61724 (by decide)]
  rfl

theorem aux61725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61725 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61725 (by decide)]
  rfl

theorem aux61726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61726 (by decide)]
  rfl

theorem aux61727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61727 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61727 (by decide)]
  rfl

theorem aux61728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61728 (by decide)]
  rfl

theorem aux61729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61729 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61729 (by decide)]
  rfl

theorem aux61730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61730 (by decide)]
  rfl

theorem aux61731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61731 (by decide)]
  rfl

theorem aux61732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61732 (by decide)]
  rfl

theorem aux61733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61733 (by decide)]
  rfl

theorem aux61734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61734 (by decide)]
  rfl

theorem aux61735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61735 (by decide)]
  rfl

theorem aux61736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61736 (by decide)]
  rfl

theorem aux61737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61737 (by decide)]
  rfl

theorem aux61738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61738 (by decide)]
  rfl

theorem aux61739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61739 (by decide)]
  rfl

theorem aux61740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61740 (by decide)]
  rfl

theorem aux61741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61741 (by decide)]
  rfl

theorem aux61742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61742 (by decide)]
  rfl

theorem aux61743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61743 (by decide)]
  rfl

theorem aux61744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61744 (by decide)]
  rfl

theorem aux61745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61745 (by decide)]
  rfl

theorem aux61746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61746 (by decide)]
  rfl

theorem aux61747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61747 (by decide)]
  rfl

theorem aux61748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61748 (by decide)]
  rfl

theorem aux61749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61749 (by decide)]
  rfl

theorem aux61750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61750 (by decide)]
  rfl

theorem aux61751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61751 (by decide)]
  rfl

theorem aux61752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61752 (by decide)]
  rfl

theorem aux61753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61753 (by decide)]
  rfl

theorem aux61754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61754 (by decide)]
  rfl

theorem aux61755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t B (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61755 (by decide)]
  rfl

theorem aux61756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t A (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61756 (by decide)]
  rfl

theorem aux61757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179728) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61757 (by decide)]
  rfl

theorem aux61758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1179728) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61758 (by decide)]
  rfl

theorem aux61759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61759 (by decide)]
  rfl

theorem aux61760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1052752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61760 (by decide)]
  rfl

theorem aux61761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61761 (by decide)]
  rfl

theorem aux61762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 1048656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61762 (by decide)]
  rfl

theorem aux61763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61763 (by decide)]
  rfl

theorem aux61764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 135248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61764 (by decide)]
  rfl

theorem aux61765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61765 (by decide)]
  rfl

theorem aux61766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61766 (by decide)]
  rfl

theorem aux61767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61767 (by decide)]
  rfl

theorem aux61768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 61768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 4]) pair_42 (PairedIndex.edgeSet 4176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 61768 (by decide)]
  rfl

theorem aux62022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62022 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62022 (by decide)]
  rfl

theorem aux62024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62024 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62024 (by decide)]
  rfl

theorem aux62026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62026 (by decide)]
  rfl

theorem aux62028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62028 (by decide)]
  rfl

theorem aux62030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62030 (by decide)]
  rfl

theorem aux62032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62032 (by decide)]
  rfl

theorem aux62034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62034 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62034 (by decide)]
  rfl

theorem aux62036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62036 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62036 (by decide)]
  rfl

theorem aux62038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62038 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62038 (by decide)]
  rfl

theorem aux62040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62040 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62040 (by decide)]
  rfl

theorem aux62042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62042 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62042 (by decide)]
  rfl

theorem aux62044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62044 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62044 (by decide)]
  rfl

theorem aux62046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62046 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62046 (by decide)]
  rfl

theorem aux62048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62048 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62048 (by decide)]
  rfl

theorem aux62050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62050 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62050 (by decide)]
  rfl

theorem aux62052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62052 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62052 (by decide)]
  rfl

theorem aux62054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62054 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62054 (by decide)]
  rfl

theorem aux62056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62056 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62056 (by decide)]
  rfl

theorem aux62058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62058 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62058 (by decide)]
  rfl

theorem aux62060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62060 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62060 (by decide)]
  rfl

theorem aux62062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62062 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62062 (by decide)]
  rfl

theorem aux62064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62064 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62064 (by decide)]
  rfl

theorem aux62066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62066 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62066 (by decide)]
  rfl

theorem aux62068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62068 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62068 (by decide)]
  rfl

theorem aux62070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62070 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62070 (by decide)]
  rfl

theorem aux62072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62072 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62072 (by decide)]
  rfl

theorem aux62074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62074 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62074 (by decide)]
  rfl

theorem aux62076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 0, 4, 5]) pair_57 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62076 (by decide)]
  rfl

theorem aux62569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62569 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62569 (by decide)]
  rfl

theorem aux62570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62570 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62570 (by decide)]
  rfl

theorem aux62571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62571 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62571 (by decide)]
  rfl

theorem aux62572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62572 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62572 (by decide)]
  rfl

theorem aux62573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62573 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62573 (by decide)]
  rfl

theorem aux62574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62574 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62574 (by decide)]
  rfl

theorem aux62575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62575 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62575 (by decide)]
  rfl

theorem aux62576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62576 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62576 (by decide)]
  rfl

theorem aux62577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62577 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62577 (by decide)]
  rfl

theorem aux62578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62578 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62578 (by decide)]
  rfl

theorem aux62579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62579 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62579 (by decide)]
  rfl

theorem aux62580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62580 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62580 (by decide)]
  rfl

theorem aux62581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62581 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62581 (by decide)]
  rfl

theorem aux62582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62582 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62582 (by decide)]
  rfl

theorem aux62583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62583 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62583 (by decide)]
  rfl

theorem aux62584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62584 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62584 (by decide)]
  rfl

theorem aux62585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62585 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62585 (by decide)]
  rfl

theorem aux62586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62586 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62586 (by decide)]
  rfl

theorem aux62587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62587 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62587 (by decide)]
  rfl

theorem aux62588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62588 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62588 (by decide)]
  rfl

theorem aux62589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62589 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62589 (by decide)]
  rfl

theorem aux62590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62590 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62590 (by decide)]
  rfl

theorem aux62591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62591 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62591 (by decide)]
  rfl

theorem aux62592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62592 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62592 (by decide)]
  rfl

theorem aux62593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62593 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62593 (by decide)]
  rfl

theorem aux62594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62594 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62594 (by decide)]
  rfl

theorem aux62595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62595 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62595 (by decide)]
  rfl

theorem aux62596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62596 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62596 (by decide)]
  rfl

theorem aux62597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62597 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62597 (by decide)]
  rfl

theorem aux62598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62598 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62598 (by decide)]
  rfl

theorem aux62599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62599 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62599 (by decide)]
  rfl

theorem aux62600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62600 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62600 (by decide)]
  rfl

theorem aux62601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62601 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62601 (by decide)]
  rfl

theorem aux62602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62602 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62602 (by decide)]
  rfl

theorem aux62603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62603 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62603 (by decide)]
  rfl

theorem aux62604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62604 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62604 (by decide)]
  rfl

theorem aux62605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62605 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62605 (by decide)]
  rfl

theorem aux62606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62606 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62606 (by decide)]
  rfl

theorem aux62607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62607 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62607 (by decide)]
  rfl

theorem aux62608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62608 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62608 (by decide)]
  rfl

theorem aux62609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62609 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62609 (by decide)]
  rfl

theorem aux62610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62610 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62610 (by decide)]
  rfl

theorem aux62611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62611 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62611 (by decide)]
  rfl

theorem aux62612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62612 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62612 (by decide)]
  rfl

theorem aux62613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62613 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62613 (by decide)]
  rfl

theorem aux62614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62614 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62614 (by decide)]
  rfl

theorem aux62615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62615 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62615 (by decide)]
  rfl

theorem aux62616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62616 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62616 (by decide)]
  rfl

theorem aux62617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62617 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62617 (by decide)]
  rfl

theorem aux62618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62618 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62618 (by decide)]
  rfl

theorem aux62619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62619 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62619 (by decide)]
  rfl

theorem aux62620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62620 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62620 (by decide)]
  rfl

theorem aux62621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62621 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62621 (by decide)]
  rfl

theorem aux62622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62622 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62622 (by decide)]
  rfl

theorem aux62623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62623 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62623 (by decide)]
  rfl

theorem aux62624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62624 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62624 (by decide)]
  rfl

theorem aux62625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62625 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62625 (by decide)]
  rfl

theorem aux62626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62626 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62626 (by decide)]
  rfl

theorem aux62627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62627 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62627 (by decide)]
  rfl

theorem aux62628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62628 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62628 (by decide)]
  rfl

theorem aux62629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62629 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62629 (by decide)]
  rfl

theorem aux62630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62630 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62630 (by decide)]
  rfl

theorem aux62631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62631 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62631 (by decide)]
  rfl

theorem aux62632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62632 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62632 (by decide)]
  rfl

theorem aux62633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62633 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62633 (by decide)]
  rfl

theorem aux62634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62634 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62634 (by decide)]
  rfl

theorem aux62635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62635 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62635 (by decide)]
  rfl

theorem aux62636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62636 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62636 (by decide)]
  rfl

theorem aux62637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62637 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62637 (by decide)]
  rfl

theorem aux62638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62638 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62638 (by decide)]
  rfl

theorem aux62639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62639 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62639 (by decide)]
  rfl

theorem aux62640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62640 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62640 (by decide)]
  rfl

theorem aux62641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62641 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62641 (by decide)]
  rfl

theorem aux62642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62642 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62642 (by decide)]
  rfl

theorem aux62643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62643 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62643 (by decide)]
  rfl

theorem aux62644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62644 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62644 (by decide)]
  rfl

theorem aux62645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62645 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62645 (by decide)]
  rfl

theorem aux62646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62646 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62646 (by decide)]
  rfl

theorem aux62647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62647 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62647 (by decide)]
  rfl

theorem aux62648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62648 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62648 (by decide)]
  rfl

theorem aux62649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62649 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62649 (by decide)]
  rfl

theorem aux62650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62650 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62650 (by decide)]
  rfl

theorem aux62651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62651 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62651 (by decide)]
  rfl

theorem aux62652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62652 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62652 (by decide)]
  rfl

theorem aux62653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62653 (by decide)]
  rfl

theorem aux62654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62654 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62654 (by decide)]
  rfl

theorem aux62655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62655 (by decide)]
  rfl

theorem aux62656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62656 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62656 (by decide)]
  rfl

theorem aux62657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62657 (by decide)]
  rfl

theorem aux62658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62658 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62658 (by decide)]
  rfl

theorem aux62659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62659 (by decide)]
  rfl

theorem aux62660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62660 (by decide)]
  rfl

theorem aux62661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62661 (by decide)]
  rfl

theorem aux62662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62662 (by decide)]
  rfl

theorem aux62663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62663 (by decide)]
  rfl

theorem aux62664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62664 (by decide)]
  rfl

theorem aux62665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62665 (by decide)]
  rfl

theorem aux62666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_29 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62666 (by decide)]
  rfl

theorem aux62667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62667 (by decide)]
  rfl

theorem aux62668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62668 (by decide)]
  rfl

theorem aux62669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62669 (by decide)]
  rfl

theorem aux62670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62670 (by decide)]
  rfl

theorem aux62671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62671 (by decide)]
  rfl

theorem aux62672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62672 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62672 (by decide)]
  rfl

theorem aux62673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62673 (by decide)]
  rfl

theorem aux62674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62674 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62674 (by decide)]
  rfl

theorem aux62675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62675 (by decide)]
  rfl

theorem aux62676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62676 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62676 (by decide)]
  rfl

theorem aux62677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62677 (by decide)]
  rfl

theorem aux62678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62678 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62678 (by decide)]
  rfl

theorem aux62679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62679 (by decide)]
  rfl

theorem aux62680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62680 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62680 (by decide)]
  rfl

theorem aux62681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62681 (by decide)]
  rfl

theorem aux62682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62682 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62682 (by decide)]
  rfl

theorem aux62683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62683 (by decide)]
  rfl

theorem aux62684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62684 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62684 (by decide)]
  rfl

theorem aux62685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62685 (by decide)]
  rfl

theorem aux62686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62686 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62686 (by decide)]
  rfl

theorem aux62687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62687 (by decide)]
  rfl

theorem aux62688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62688 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62688 (by decide)]
  rfl

theorem aux62689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62689 (by decide)]
  rfl

theorem aux62690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62690 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62690 (by decide)]
  rfl

theorem aux62691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62691 (by decide)]
  rfl

theorem aux62692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62692 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62692 (by decide)]
  rfl

theorem aux62693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62693 (by decide)]
  rfl

theorem aux62694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62694 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62694 (by decide)]
  rfl

theorem aux62695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62695 (by decide)]
  rfl

theorem aux62696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62696 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62696 (by decide)]
  rfl

theorem aux62697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62697 (by decide)]
  rfl

theorem aux62698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62698 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62698 (by decide)]
  rfl

theorem aux62699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62699 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62699 (by decide)]
  rfl

theorem aux62700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62700 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62700 (by decide)]
  rfl

theorem aux62701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62701 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62701 (by decide)]
  rfl

theorem aux62702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62702 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62702 (by decide)]
  rfl

theorem aux62703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62703 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62703 (by decide)]
  rfl

theorem aux62704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62704 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62704 (by decide)]
  rfl

theorem aux62705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62705 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62705 (by decide)]
  rfl

theorem aux62706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62706 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62706 (by decide)]
  rfl

theorem aux62707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62707 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62707 (by decide)]
  rfl

theorem aux62708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62708 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62708 (by decide)]
  rfl

theorem aux62709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62709 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62709 (by decide)]
  rfl

theorem aux62710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62710 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62710 (by decide)]
  rfl

theorem aux62711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62711 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62711 (by decide)]
  rfl

theorem aux62712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62712 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62712 (by decide)]
  rfl

theorem aux62713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62713 (by decide)]
  rfl

theorem aux62714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62714 (by decide)]
  rfl

theorem aux62715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62715 (by decide)]
  rfl

theorem aux62716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62716 (by decide)]
  rfl

theorem aux62717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62717 (by decide)]
  rfl

theorem aux62718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62718 (by decide)]
  rfl

theorem aux62719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62719 (by decide)]
  rfl

theorem aux62720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62720 (by decide)]
  rfl

theorem aux62721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62721 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62721 (by decide)]
  rfl

theorem aux62722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 2]) pair_23 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62722 (by decide)]
  rfl

theorem aux62723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62723 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62723 (by decide)]
  rfl

theorem aux62724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62724 (by decide)]
  rfl

theorem aux62725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62725 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62725 (by decide)]
  rfl

theorem aux62726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62726 (by decide)]
  rfl

theorem aux62727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62727 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62727 (by decide)]
  rfl

theorem aux62728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62728 (by decide)]
  rfl

theorem aux62729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62729 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62729 (by decide)]
  rfl

theorem aux62730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62730 (by decide)]
  rfl

theorem aux62731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62731 (by decide)]
  rfl

theorem aux62732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62732 (by decide)]
  rfl

theorem aux62733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62733 (by decide)]
  rfl

theorem aux62734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62734 (by decide)]
  rfl

theorem aux62735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62735 (by decide)]
  rfl

theorem aux62736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62736 (by decide)]
  rfl

theorem aux62737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62737 (by decide)]
  rfl

theorem aux62738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62738 (by decide)]
  rfl

theorem aux62739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62739 (by decide)]
  rfl

theorem aux62740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62740 (by decide)]
  rfl

theorem aux62741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62741 (by decide)]
  rfl

theorem aux62742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62742 (by decide)]
  rfl

theorem aux62743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62743 (by decide)]
  rfl

theorem aux62744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62744 (by decide)]
  rfl

theorem aux62745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62745 (by decide)]
  rfl

theorem aux62746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62746 (by decide)]
  rfl

theorem aux62747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62747 (by decide)]
  rfl

theorem aux62748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62748 (by decide)]
  rfl

theorem aux62749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62749 (by decide)]
  rfl

theorem aux62750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62750 (by decide)]
  rfl

theorem aux62751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62751 (by decide)]
  rfl

theorem aux62752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62752 (by decide)]
  rfl

theorem aux62753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62753 (by decide)]
  rfl

theorem aux62754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62754 (by decide)]
  rfl

theorem aux62755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62755 (by decide)]
  rfl

theorem aux62756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62756 (by decide)]
  rfl

theorem aux62757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62757 (by decide)]
  rfl

theorem aux62758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62758 (by decide)]
  rfl

theorem aux62759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62759 (by decide)]
  rfl

theorem aux62760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62760 (by decide)]
  rfl

theorem aux62761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62761 (by decide)]
  rfl

theorem aux62762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62762 (by decide)]
  rfl

theorem aux62763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62763 (by decide)]
  rfl

theorem aux62764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62764 (by decide)]
  rfl

theorem aux62765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62765 (by decide)]
  rfl

theorem aux62766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62766 (by decide)]
  rfl

theorem aux62767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62767 (by decide)]
  rfl

theorem aux62768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62768 (by decide)]
  rfl

theorem aux62769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62769 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62769 (by decide)]
  rfl

theorem aux62770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62770 (by decide)]
  rfl

theorem aux62771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62771 (by decide)]
  rfl

theorem aux62772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62772 (by decide)]
  rfl

theorem aux62773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62773 (by decide)]
  rfl

theorem aux62774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62774 (by decide)]
  rfl

theorem aux62775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62775 (by decide)]
  rfl

theorem aux62776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62776 (by decide)]
  rfl

theorem aux62777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62777 (by decide)]
  rfl

theorem aux62778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62778 (by decide)]
  rfl

theorem aux62779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62779 (by decide)]
  rfl

theorem aux62780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62780 (by decide)]
  rfl

theorem aux62781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62781 (by decide)]
  rfl

theorem aux62782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62782 (by decide)]
  rfl

theorem aux62783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62783 (by decide)]
  rfl

theorem aux62784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62784 (by decide)]
  rfl

theorem aux62785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62785 (by decide)]
  rfl

theorem aux62786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62786 (by decide)]
  rfl

theorem aux62787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62787 (by decide)]
  rfl

theorem aux62788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62788 (by decide)]
  rfl

theorem aux62789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62789 (by decide)]
  rfl

theorem aux62790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62790 (by decide)]
  rfl

theorem aux62791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62791 (by decide)]
  rfl

theorem aux62792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62792 (by decide)]
  rfl

theorem aux62793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62793 (by decide)]
  rfl

theorem aux62794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62794 (by decide)]
  rfl

theorem aux62795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62795 (by decide)]
  rfl

theorem aux62796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62796 (by decide)]
  rfl

theorem aux62797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62797 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62797 (by decide)]
  rfl

theorem aux62798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62798 (by decide)]
  rfl

theorem aux62799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62799 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62799 (by decide)]
  rfl

theorem aux62800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62800 (by decide)]
  rfl

theorem aux62801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62801 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62801 (by decide)]
  rfl

theorem aux62802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62802 (by decide)]
  rfl

theorem aux62803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62803 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62803 (by decide)]
  rfl

theorem aux62804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62804 (by decide)]
  rfl

theorem aux62805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62805 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62805 (by decide)]
  rfl

theorem aux62806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62806 (by decide)]
  rfl

theorem aux62807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62807 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62807 (by decide)]
  rfl

theorem aux62808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62808 (by decide)]
  rfl

theorem aux62809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62809 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62809 (by decide)]
  rfl

theorem aux62810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62810 (by decide)]
  rfl

theorem aux62811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62811 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62811 (by decide)]
  rfl

theorem aux62812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62812 (by decide)]
  rfl

theorem aux62813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62813 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62813 (by decide)]
  rfl

theorem aux62814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62814 (by decide)]
  rfl

theorem aux62815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62815 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62815 (by decide)]
  rfl

theorem aux62816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62816 (by decide)]
  rfl

theorem aux62817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62817 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62817 (by decide)]
  rfl

theorem aux62818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62818 (by decide)]
  rfl

theorem aux62819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62819 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62819 (by decide)]
  rfl

theorem aux62820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62820 (by decide)]
  rfl

theorem aux62821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62821 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62821 (by decide)]
  rfl

theorem aux62822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62822 (by decide)]
  rfl

theorem aux62823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62823 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62823 (by decide)]
  rfl

theorem aux62824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62824 (by decide)]
  rfl

theorem aux62825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62825 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62825 (by decide)]
  rfl

theorem aux62826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62826 (by decide)]
  rfl

theorem aux62827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62827 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62827 (by decide)]
  rfl

theorem aux62828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62828 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62828 (by decide)]
  rfl

theorem aux62829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62829 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62829 (by decide)]
  rfl

theorem aux62830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62830 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62830 (by decide)]
  rfl

theorem aux62831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62831 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62831 (by decide)]
  rfl

theorem aux62832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62832 (by decide)]
  rfl

theorem aux62833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62833 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62833 (by decide)]
  rfl

theorem aux62834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62834 (by decide)]
  rfl

theorem aux62835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62835 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62835 (by decide)]
  rfl

theorem aux62836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62836 (by decide)]
  rfl

theorem aux62837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62837 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62837 (by decide)]
  rfl

theorem aux62838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62838 (by decide)]
  rfl

theorem aux62839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62839 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62839 (by decide)]
  rfl

theorem aux62840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62840 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62840 (by decide)]
  rfl

theorem aux62841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62841 (by decide)]
  rfl

theorem aux62842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62842 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62842 (by decide)]
  rfl

theorem aux62843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62843 (by decide)]
  rfl

theorem aux62844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62844 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62844 (by decide)]
  rfl

theorem aux62845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62845 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62845 (by decide)]
  rfl

theorem aux62846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62846 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62846 (by decide)]
  rfl

theorem aux62847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62847 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62847 (by decide)]
  rfl

theorem aux62848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62848 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62848 (by decide)]
  rfl

theorem aux62849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62849 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62849 (by decide)]
  rfl

theorem aux62850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62850 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62850 (by decide)]
  rfl

theorem aux62851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62851 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62851 (by decide)]
  rfl

theorem aux62852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62852 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62852 (by decide)]
  rfl

theorem aux62853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62853 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62853 (by decide)]
  rfl

theorem aux62854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62854 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62854 (by decide)]
  rfl

theorem aux62855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62855 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62855 (by decide)]
  rfl

theorem aux62856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62856 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62856 (by decide)]
  rfl

theorem aux62857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62857 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62857 (by decide)]
  rfl

theorem aux62858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62858 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62858 (by decide)]
  rfl

theorem aux62859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62859 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62859 (by decide)]
  rfl

theorem aux62860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62860 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62860 (by decide)]
  rfl

theorem aux62861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62861 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62861 (by decide)]
  rfl

theorem aux62862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62862 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62862 (by decide)]
  rfl

theorem aux62863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62863 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62863 (by decide)]
  rfl

theorem aux62864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62864 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62864 (by decide)]
  rfl

theorem aux62865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62865 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62865 (by decide)]
  rfl

theorem aux62866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62866 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62866 (by decide)]
  rfl

theorem aux62867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62867 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62867 (by decide)]
  rfl

theorem aux62868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62868 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62868 (by decide)]
  rfl

theorem aux62869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62869 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62869 (by decide)]
  rfl

theorem aux62870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62870 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62870 (by decide)]
  rfl

theorem aux62871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62871 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62871 (by decide)]
  rfl

theorem aux62872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62872 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62872 (by decide)]
  rfl

theorem aux62873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62873 (by decide)]
  rfl

theorem aux62874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62874 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62874 (by decide)]
  rfl

theorem aux62875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62875 (by decide)]
  rfl

theorem aux62876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62876 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62876 (by decide)]
  rfl

theorem aux62877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62877 (by decide)]
  rfl

theorem aux62878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62878 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62878 (by decide)]
  rfl

theorem aux62879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62879 (by decide)]
  rfl

theorem aux62880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62880 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62880 (by decide)]
  rfl

theorem aux62881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62881 (by decide)]
  rfl

theorem aux62882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62882 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62882 (by decide)]
  rfl

theorem aux62883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62883 (by decide)]
  rfl

theorem aux62884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62884 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62884 (by decide)]
  rfl

theorem aux62885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62885 (by decide)]
  rfl

theorem aux62886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62886 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62886 (by decide)]
  rfl

theorem aux62887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62887 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62887 (by decide)]
  rfl

theorem aux62888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62888 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62888 (by decide)]
  rfl

theorem aux62889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62889 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62889 (by decide)]
  rfl

theorem aux62890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62890 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62890 (by decide)]
  rfl

theorem aux62891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62891 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62891 (by decide)]
  rfl

theorem aux62892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62892 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62892 (by decide)]
  rfl

theorem aux62893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62893 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62893 (by decide)]
  rfl

theorem aux62894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62894 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62894 (by decide)]
  rfl

theorem aux62895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62895 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62895 (by decide)]
  rfl

theorem aux62896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62896 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62896 (by decide)]
  rfl

theorem aux62897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62897 (by decide)]
  rfl

theorem aux62898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62898 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62898 (by decide)]
  rfl

theorem aux62899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62899 (by decide)]
  rfl

theorem aux62900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62900 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62900 (by decide)]
  rfl

theorem aux62901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62901 (by decide)]
  rfl

theorem aux62902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62902 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62902 (by decide)]
  rfl

theorem aux62903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62903 (by decide)]
  rfl

theorem aux62904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62904 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62904 (by decide)]
  rfl

theorem aux62905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62905 (by decide)]
  rfl

theorem aux62906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62906 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62906 (by decide)]
  rfl

theorem aux62907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62907 (by decide)]
  rfl

theorem aux62908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62908 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62908 (by decide)]
  rfl

theorem aux62909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62909 (by decide)]
  rfl

theorem aux62910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62910 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62910 (by decide)]
  rfl

theorem aux62911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62911 (by decide)]
  rfl

theorem aux62912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62912 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62912 (by decide)]
  rfl

theorem aux62913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62913 (by decide)]
  rfl

theorem aux62914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62914 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62914 (by decide)]
  rfl

theorem aux62915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62915 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62915 (by decide)]
  rfl

theorem aux62916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62916 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62916 (by decide)]
  rfl

theorem aux62917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62917 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62917 (by decide)]
  rfl

theorem aux62918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 62918 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_8 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 62918 (by decide)]
  rfl

theorem aux63075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63075 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63075 (by decide)]
  rfl

theorem aux63076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63076 (by decide)]
  rfl

theorem aux63077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63077 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63077 (by decide)]
  rfl

theorem aux63078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63078 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63078 (by decide)]
  rfl

theorem aux63079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63079 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63079 (by decide)]
  rfl

theorem aux63080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63080 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63080 (by decide)]
  rfl

theorem aux63081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63081 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63081 (by decide)]
  rfl

theorem aux63082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63082 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63082 (by decide)]
  rfl

theorem aux63083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63083 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63083 (by decide)]
  rfl

theorem aux63084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63084 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63084 (by decide)]
  rfl

theorem aux63085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63085 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63085 (by decide)]
  rfl

theorem aux63086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63086 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63086 (by decide)]
  rfl

theorem aux63087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63087 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63087 (by decide)]
  rfl

theorem aux63088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63088 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63088 (by decide)]
  rfl

theorem aux63089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63089 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63089 (by decide)]
  rfl

theorem aux63090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63090 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63090 (by decide)]
  rfl

theorem aux63091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63091 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63091 (by decide)]
  rfl

theorem aux63092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63092 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63092 (by decide)]
  rfl

theorem aux63093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63093 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63093 (by decide)]
  rfl

theorem aux63094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63094 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63094 (by decide)]
  rfl

theorem aux63095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63095 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63095 (by decide)]
  rfl

theorem aux63096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63096 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63096 (by decide)]
  rfl

theorem aux63097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63097 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63097 (by decide)]
  rfl

theorem aux63098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63098 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_23 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63098 (by decide)]
  rfl

theorem aux63099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63099 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63099 (by decide)]
  rfl

theorem aux63100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63100 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63100 (by decide)]
  rfl

theorem aux63101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63101 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63101 (by decide)]
  rfl

theorem aux63102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63102 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63102 (by decide)]
  rfl

theorem aux63103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63103 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63103 (by decide)]
  rfl

theorem aux63104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63104 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63104 (by decide)]
  rfl

theorem aux63105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63105 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63105 (by decide)]
  rfl

theorem aux63106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63106 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63106 (by decide)]
  rfl

theorem aux63107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63107 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63107 (by decide)]
  rfl

theorem aux63108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63108 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63108 (by decide)]
  rfl

theorem aux63109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63109 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63109 (by decide)]
  rfl

theorem aux63110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63110 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63110 (by decide)]
  rfl

theorem aux63111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63111 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63111 (by decide)]
  rfl

theorem aux63112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63112 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63112 (by decide)]
  rfl

theorem aux63113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63113 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63113 (by decide)]
  rfl

theorem aux63114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63114 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63114 (by decide)]
  rfl

theorem aux63115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63115 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63115 (by decide)]
  rfl

theorem aux63116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63116 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63116 (by decide)]
  rfl

theorem aux63117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63117 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63117 (by decide)]
  rfl

theorem aux63118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63118 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63118 (by decide)]
  rfl

theorem aux63119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63119 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63119 (by decide)]
  rfl

theorem aux63120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63120 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63120 (by decide)]
  rfl

theorem aux63121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63121 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63121 (by decide)]
  rfl

theorem aux63122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63122 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_25 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63122 (by decide)]
  rfl

theorem aux63123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63123 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63123 (by decide)]
  rfl

theorem aux63124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63124 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63124 (by decide)]
  rfl

theorem aux63125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63125 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63125 (by decide)]
  rfl

theorem aux63126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63126 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63126 (by decide)]
  rfl

theorem aux63127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63127 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63127 (by decide)]
  rfl

theorem aux63128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63128 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63128 (by decide)]
  rfl

theorem aux63129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63129 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63129 (by decide)]
  rfl

theorem aux63130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63130 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63130 (by decide)]
  rfl

theorem aux63131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63131 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63131 (by decide)]
  rfl

theorem aux63132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63132 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63132 (by decide)]
  rfl

theorem aux63133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63133 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63133 (by decide)]
  rfl

theorem aux63134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63134 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63134 (by decide)]
  rfl

theorem aux63135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63135 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63135 (by decide)]
  rfl

theorem aux63136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63136 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63136 (by decide)]
  rfl

theorem aux63137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63137 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63137 (by decide)]
  rfl

theorem aux63138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63138 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63138 (by decide)]
  rfl

theorem aux63139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63139 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63139 (by decide)]
  rfl

theorem aux63140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63140 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63140 (by decide)]
  rfl

theorem aux63141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63141 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63141 (by decide)]
  rfl

theorem aux63142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63142 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63142 (by decide)]
  rfl

theorem aux63143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63143 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63143 (by decide)]
  rfl

theorem aux63144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63144 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63144 (by decide)]
  rfl

theorem aux63145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63145 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63145 (by decide)]
  rfl

theorem aux63146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63146 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63146 (by decide)]
  rfl

theorem aux63147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63147 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63147 (by decide)]
  rfl

theorem aux63148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63148 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63148 (by decide)]
  rfl

theorem aux63149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63149 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63149 (by decide)]
  rfl

theorem aux63150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63150 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63150 (by decide)]
  rfl

theorem aux63151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63151 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63151 (by decide)]
  rfl

theorem aux63152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63152 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63152 (by decide)]
  rfl

theorem aux63153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63153 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63153 (by decide)]
  rfl

theorem aux63154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63154 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63154 (by decide)]
  rfl

theorem aux63155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63155 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63155 (by decide)]
  rfl

theorem aux63156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63156 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63156 (by decide)]
  rfl

theorem aux63157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63157 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63157 (by decide)]
  rfl

theorem aux63158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63158 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63158 (by decide)]
  rfl

theorem aux63159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63159 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63159 (by decide)]
  rfl

theorem aux63160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63160 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63160 (by decide)]
  rfl

theorem aux63161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63161 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63161 (by decide)]
  rfl

theorem aux63162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63162 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63162 (by decide)]
  rfl

theorem aux63163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63163 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63163 (by decide)]
  rfl

theorem aux63164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63164 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63164 (by decide)]
  rfl

theorem aux63165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63165 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63165 (by decide)]
  rfl

theorem aux63166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63166 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63166 (by decide)]
  rfl

theorem aux63167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63167 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63167 (by decide)]
  rfl

theorem aux63168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63168 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63168 (by decide)]
  rfl

theorem aux63169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63169 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63169 (by decide)]
  rfl

theorem aux63170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63170 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63170 (by decide)]
  rfl

theorem aux63171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63171 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63171 (by decide)]
  rfl

theorem aux63172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63172 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63172 (by decide)]
  rfl

theorem aux63173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63173 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63173 (by decide)]
  rfl

theorem aux63174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63174 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63174 (by decide)]
  rfl

theorem aux63175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63175 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63175 (by decide)]
  rfl

theorem aux63176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63176 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63176 (by decide)]
  rfl

theorem aux63177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63177 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63177 (by decide)]
  rfl

theorem aux63178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63178 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 3]) pair_30 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63178 (by decide)]
  rfl

theorem aux63385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63385 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63385 (by decide)]
  rfl

theorem aux63386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63386 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63386 (by decide)]
  rfl

theorem aux63387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63387 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63387 (by decide)]
  rfl

theorem aux63388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63388 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63388 (by decide)]
  rfl

theorem aux63389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63389 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63389 (by decide)]
  rfl

theorem aux63390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63390 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63390 (by decide)]
  rfl

theorem aux63391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63391 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63391 (by decide)]
  rfl

theorem aux63392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63392 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63392 (by decide)]
  rfl

theorem aux63393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63393 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63393 (by decide)]
  rfl

theorem aux63394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63394 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63394 (by decide)]
  rfl

theorem aux63395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63395 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63395 (by decide)]
  rfl

theorem aux63396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63396 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63396 (by decide)]
  rfl

theorem aux63397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63397 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63397 (by decide)]
  rfl

theorem aux63398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63398 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63398 (by decide)]
  rfl

theorem aux63399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63399 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63399 (by decide)]
  rfl

theorem aux63400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63400 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63400 (by decide)]
  rfl

theorem aux63401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63401 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63401 (by decide)]
  rfl

theorem aux63402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63402 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63402 (by decide)]
  rfl

theorem aux63403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63403 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63403 (by decide)]
  rfl

theorem aux63404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63404 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63404 (by decide)]
  rfl

theorem aux63405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63405 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63405 (by decide)]
  rfl

theorem aux63406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63406 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63406 (by decide)]
  rfl

theorem aux63407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63407 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63407 (by decide)]
  rfl

theorem aux63408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63408 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63408 (by decide)]
  rfl

theorem aux63409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63409 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63409 (by decide)]
  rfl

theorem aux63410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63410 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63410 (by decide)]
  rfl

theorem aux63411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63411 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63411 (by decide)]
  rfl

theorem aux63412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63412 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63412 (by decide)]
  rfl

theorem aux63413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63413 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63413 (by decide)]
  rfl

theorem aux63414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63414 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63414 (by decide)]
  rfl

theorem aux63415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63415 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63415 (by decide)]
  rfl

theorem aux63416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63416 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63416 (by decide)]
  rfl

theorem aux63417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63417 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63417 (by decide)]
  rfl

theorem aux63418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63418 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63418 (by decide)]
  rfl

theorem aux63419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63419 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63419 (by decide)]
  rfl

theorem aux63420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63420 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63420 (by decide)]
  rfl

theorem aux63421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63421 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63421 (by decide)]
  rfl

theorem aux63422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63422 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63422 (by decide)]
  rfl

theorem aux63423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63423 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63423 (by decide)]
  rfl

theorem aux63424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63424 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63424 (by decide)]
  rfl

theorem aux63425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63425 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63425 (by decide)]
  rfl

theorem aux63426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63426 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63426 (by decide)]
  rfl

theorem aux63427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63427 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63427 (by decide)]
  rfl

theorem aux63428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63428 (by decide)]
  rfl

theorem aux63429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63429 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63429 (by decide)]
  rfl

theorem aux63430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63430 (by decide)]
  rfl

theorem aux63431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63431 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63431 (by decide)]
  rfl

theorem aux63432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63432 (by decide)]
  rfl

theorem aux63433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63433 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63433 (by decide)]
  rfl

theorem aux63434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63434 (by decide)]
  rfl

theorem aux63435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63435 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63435 (by decide)]
  rfl

theorem aux63436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63436 (by decide)]
  rfl

theorem aux63437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63437 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63437 (by decide)]
  rfl

theorem aux63438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63438 (by decide)]
  rfl

theorem aux63439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63439 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63439 (by decide)]
  rfl

theorem aux63440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_27 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63440 (by decide)]
  rfl

theorem aux63506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_31 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63506 (by decide)]
  rfl

theorem aux63510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_31 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63510 (by decide)]
  rfl

theorem aux63518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_31 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63518 (by decide)]
  rfl

theorem aux63526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63526 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 2, 4]) pair_31 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63526 (by decide)]
  rfl

theorem aux63649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63649 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63649 (by decide)]
  rfl

theorem aux63650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63650 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63650 (by decide)]
  rfl

theorem aux63651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63651 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63651 (by decide)]
  rfl

theorem aux63652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63652 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63652 (by decide)]
  rfl

theorem aux63653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63653 (by decide)]
  rfl

theorem aux63654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63654 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63654 (by decide)]
  rfl

theorem aux63655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63655 (by decide)]
  rfl

theorem aux63656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63656 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63656 (by decide)]
  rfl

theorem aux63657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63657 (by decide)]
  rfl

theorem aux63658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63658 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63658 (by decide)]
  rfl

theorem aux63659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63659 (by decide)]
  rfl

theorem aux63660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63660 (by decide)]
  rfl

theorem aux63661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63661 (by decide)]
  rfl

theorem aux63662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63662 (by decide)]
  rfl

theorem aux63663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63663 (by decide)]
  rfl

theorem aux63664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63664 (by decide)]
  rfl

theorem aux63665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63665 (by decide)]
  rfl

theorem aux63666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63666 (by decide)]
  rfl

theorem aux63667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63667 (by decide)]
  rfl

theorem aux63668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63668 (by decide)]
  rfl

theorem aux63669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63669 (by decide)]
  rfl

theorem aux63670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63670 (by decide)]
  rfl

theorem aux63671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63671 (by decide)]
  rfl

theorem aux63672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63672 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63672 (by decide)]
  rfl

theorem aux63673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63673 (by decide)]
  rfl

theorem aux63674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63674 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63674 (by decide)]
  rfl

theorem aux63675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63675 (by decide)]
  rfl

theorem aux63676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63676 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63676 (by decide)]
  rfl

theorem aux63677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63677 (by decide)]
  rfl

theorem aux63678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63678 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63678 (by decide)]
  rfl

theorem aux63679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63679 (by decide)]
  rfl

theorem aux63680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63680 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63680 (by decide)]
  rfl

theorem aux63681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63681 (by decide)]
  rfl

theorem aux63682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63682 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63682 (by decide)]
  rfl

theorem aux63683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63683 (by decide)]
  rfl

theorem aux63684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63684 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63684 (by decide)]
  rfl

theorem aux63685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63685 (by decide)]
  rfl

theorem aux63686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63686 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63686 (by decide)]
  rfl

theorem aux63687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63687 (by decide)]
  rfl

theorem aux63688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63688 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63688 (by decide)]
  rfl

theorem aux63689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63689 (by decide)]
  rfl

theorem aux63690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63690 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63690 (by decide)]
  rfl

theorem aux63691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63691 (by decide)]
  rfl

theorem aux63692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63692 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63692 (by decide)]
  rfl

theorem aux63693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63693 (by decide)]
  rfl

theorem aux63694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63694 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63694 (by decide)]
  rfl

theorem aux63695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63695 (by decide)]
  rfl

theorem aux63696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63696 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63696 (by decide)]
  rfl

theorem aux63697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63697 (by decide)]
  rfl

theorem aux63698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63698 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63698 (by decide)]
  rfl

theorem aux63699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63699 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63699 (by decide)]
  rfl

theorem aux63700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63700 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63700 (by decide)]
  rfl

theorem aux63701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63701 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63701 (by decide)]
  rfl

theorem aux63702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63702 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63702 (by decide)]
  rfl

theorem aux63703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63703 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63703 (by decide)]
  rfl

theorem aux63704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63704 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63704 (by decide)]
  rfl

theorem aux63705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63705 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63705 (by decide)]
  rfl

theorem aux63706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63706 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63706 (by decide)]
  rfl

theorem aux63707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63707 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63707 (by decide)]
  rfl

theorem aux63708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63708 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63708 (by decide)]
  rfl

theorem aux63709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63709 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63709 (by decide)]
  rfl

theorem aux63710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63710 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63710 (by decide)]
  rfl

theorem aux63711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63711 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63711 (by decide)]
  rfl

theorem aux63712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63712 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63712 (by decide)]
  rfl

theorem aux63713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63713 (by decide)]
  rfl

theorem aux63714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63714 (by decide)]
  rfl

theorem aux63715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63715 (by decide)]
  rfl

theorem aux63716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63716 (by decide)]
  rfl

theorem aux63717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63717 (by decide)]
  rfl

theorem aux63718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63718 (by decide)]
  rfl

theorem aux63719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63719 (by decide)]
  rfl

theorem aux63720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63720 (by decide)]
  rfl

theorem aux63721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63721 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63721 (by decide)]
  rfl

theorem aux63722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63722 (by decide)]
  rfl

theorem aux63723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63723 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63723 (by decide)]
  rfl

theorem aux63724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63724 (by decide)]
  rfl

theorem aux63725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63725 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63725 (by decide)]
  rfl

theorem aux63726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63726 (by decide)]
  rfl

theorem aux63727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63727 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63727 (by decide)]
  rfl

theorem aux63728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63728 (by decide)]
  rfl

theorem aux63729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63729 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63729 (by decide)]
  rfl

theorem aux63730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63730 (by decide)]
  rfl

theorem aux63731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63731 (by decide)]
  rfl

theorem aux63732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63732 (by decide)]
  rfl

theorem aux63733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63733 (by decide)]
  rfl

theorem aux63734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63734 (by decide)]
  rfl

theorem aux63735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63735 (by decide)]
  rfl

theorem aux63736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63736 (by decide)]
  rfl

theorem aux63737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63737 (by decide)]
  rfl

theorem aux63738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63738 (by decide)]
  rfl

theorem aux63739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63739 (by decide)]
  rfl

theorem aux63740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63740 (by decide)]
  rfl

theorem aux63741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63741 (by decide)]
  rfl

theorem aux63742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63742 (by decide)]
  rfl

theorem aux63743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63743 (by decide)]
  rfl

theorem aux63744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63744 (by decide)]
  rfl

theorem aux63745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63745 (by decide)]
  rfl

theorem aux63746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63746 (by decide)]
  rfl

theorem aux63747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63747 (by decide)]
  rfl

theorem aux63748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63748 (by decide)]
  rfl

theorem aux63749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63749 (by decide)]
  rfl

theorem aux63750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63750 (by decide)]
  rfl

theorem aux63751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63751 (by decide)]
  rfl

theorem aux63752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63752 (by decide)]
  rfl

theorem aux63753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63753 (by decide)]
  rfl

theorem aux63754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63754 (by decide)]
  rfl

theorem aux63755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63755 (by decide)]
  rfl

theorem aux63756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63756 (by decide)]
  rfl

theorem aux63757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63757 (by decide)]
  rfl

theorem aux63758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63758 (by decide)]
  rfl

theorem aux63759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63759 (by decide)]
  rfl

theorem aux63760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63760 (by decide)]
  rfl

theorem aux63761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63761 (by decide)]
  rfl

theorem aux63762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63762 (by decide)]
  rfl

theorem aux63763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63763 (by decide)]
  rfl

theorem aux63764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63764 (by decide)]
  rfl

theorem aux63765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63765 (by decide)]
  rfl

theorem aux63766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63766 (by decide)]
  rfl

theorem aux63767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63767 (by decide)]
  rfl

theorem aux63768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63768 (by decide)]
  rfl

theorem aux63769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63769 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63769 (by decide)]
  rfl

theorem aux63770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63770 (by decide)]
  rfl

theorem aux63771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63771 (by decide)]
  rfl

theorem aux63772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63772 (by decide)]
  rfl

theorem aux63773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63773 (by decide)]
  rfl

theorem aux63774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63774 (by decide)]
  rfl

theorem aux63775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63775 (by decide)]
  rfl

theorem aux63776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63776 (by decide)]
  rfl

theorem aux63777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63777 (by decide)]
  rfl

theorem aux63778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63778 (by decide)]
  rfl

theorem aux63779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63779 (by decide)]
  rfl

theorem aux63780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63780 (by decide)]
  rfl

theorem aux63781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63781 (by decide)]
  rfl

theorem aux63782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63782 (by decide)]
  rfl

theorem aux63783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63783 (by decide)]
  rfl

theorem aux63784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63784 (by decide)]
  rfl

theorem aux63785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63785 (by decide)]
  rfl

theorem aux63786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63786 (by decide)]
  rfl

theorem aux63787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63787 (by decide)]
  rfl

theorem aux63788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63788 (by decide)]
  rfl

theorem aux63789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63789 (by decide)]
  rfl

theorem aux63790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63790 (by decide)]
  rfl

theorem aux63791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63791 (by decide)]
  rfl

theorem aux63792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63792 (by decide)]
  rfl

theorem aux63793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63793 (by decide)]
  rfl

theorem aux63794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63794 (by decide)]
  rfl

theorem aux63795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63795 (by decide)]
  rfl

theorem aux63796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63796 (by decide)]
  rfl

theorem aux63797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63797 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63797 (by decide)]
  rfl

theorem aux63798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63798 (by decide)]
  rfl

theorem aux63799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63799 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63799 (by decide)]
  rfl

theorem aux63800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63800 (by decide)]
  rfl

theorem aux63801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63801 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63801 (by decide)]
  rfl

theorem aux63802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63802 (by decide)]
  rfl

theorem aux63803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63803 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63803 (by decide)]
  rfl

theorem aux63804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63804 (by decide)]
  rfl

theorem aux63805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63805 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63805 (by decide)]
  rfl

theorem aux63806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63806 (by decide)]
  rfl

theorem aux63807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63807 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63807 (by decide)]
  rfl

theorem aux63808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63808 (by decide)]
  rfl

theorem aux63809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63809 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63809 (by decide)]
  rfl

theorem aux63810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63810 (by decide)]
  rfl

theorem aux63811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63811 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63811 (by decide)]
  rfl

theorem aux63812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63812 (by decide)]
  rfl

theorem aux63813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63813 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63813 (by decide)]
  rfl

theorem aux63814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63814 (by decide)]
  rfl

theorem aux63815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63815 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63815 (by decide)]
  rfl

theorem aux63816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63816 (by decide)]
  rfl

theorem aux63817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63817 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63817 (by decide)]
  rfl

theorem aux63818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63818 (by decide)]
  rfl

theorem aux63819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63819 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63819 (by decide)]
  rfl

theorem aux63820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63820 (by decide)]
  rfl

theorem aux63821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63821 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63821 (by decide)]
  rfl

theorem aux63822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63822 (by decide)]
  rfl

theorem aux63823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63823 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63823 (by decide)]
  rfl

theorem aux63824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63824 (by decide)]
  rfl

theorem aux63825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63825 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63825 (by decide)]
  rfl

theorem aux63826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63826 (by decide)]
  rfl

theorem aux63827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63827 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63827 (by decide)]
  rfl

theorem aux63828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63828 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63828 (by decide)]
  rfl

theorem aux63829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63829 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63829 (by decide)]
  rfl

theorem aux63830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63830 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63830 (by decide)]
  rfl

theorem aux63831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63831 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63831 (by decide)]
  rfl

theorem aux63832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63832 (by decide)]
  rfl

theorem aux63833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63833 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63833 (by decide)]
  rfl

theorem aux63834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63834 (by decide)]
  rfl

theorem aux63835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63835 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63835 (by decide)]
  rfl

theorem aux63836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63836 (by decide)]
  rfl

theorem aux63837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63837 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63837 (by decide)]
  rfl

theorem aux63838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63838 (by decide)]
  rfl

theorem aux63839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63839 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63839 (by decide)]
  rfl

theorem aux63840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63840 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63840 (by decide)]
  rfl

theorem aux63841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63841 (by decide)]
  rfl

theorem aux63842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63842 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63842 (by decide)]
  rfl

theorem aux63843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63843 (by decide)]
  rfl

theorem aux63844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 63844 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_6 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 63844 (by decide)]
  rfl

theorem aux64001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64001 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64001 (by decide)]
  rfl

theorem aux64002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64002 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64002 (by decide)]
  rfl

theorem aux64003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64003 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64003 (by decide)]
  rfl

theorem aux64004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64004 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64004 (by decide)]
  rfl

theorem aux64005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64005 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64005 (by decide)]
  rfl

theorem aux64006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64006 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64006 (by decide)]
  rfl

theorem aux64007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64007 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64007 (by decide)]
  rfl

theorem aux64008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64008 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64008 (by decide)]
  rfl

theorem aux64009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64009 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64009 (by decide)]
  rfl

theorem aux64010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64010 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64010 (by decide)]
  rfl

theorem aux64011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64011 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64011 (by decide)]
  rfl

theorem aux64012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64012 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64012 (by decide)]
  rfl

theorem aux64013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64013 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64013 (by decide)]
  rfl

theorem aux64014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64014 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64014 (by decide)]
  rfl

theorem aux64015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64015 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64015 (by decide)]
  rfl

theorem aux64016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64016 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64016 (by decide)]
  rfl

theorem aux64017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64017 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64017 (by decide)]
  rfl

theorem aux64018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64018 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64018 (by decide)]
  rfl

theorem aux64019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64019 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64019 (by decide)]
  rfl

theorem aux64020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64020 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64020 (by decide)]
  rfl

theorem aux64021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64021 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64021 (by decide)]
  rfl

theorem aux64022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64022 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64022 (by decide)]
  rfl

theorem aux64023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64023 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64023 (by decide)]
  rfl

theorem aux64024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64024 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_25 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64024 (by decide)]
  rfl

theorem aux64025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64025 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64025 (by decide)]
  rfl

theorem aux64026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64026 (by decide)]
  rfl

theorem aux64027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64027 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64027 (by decide)]
  rfl

theorem aux64028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64028 (by decide)]
  rfl

theorem aux64029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64029 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64029 (by decide)]
  rfl

theorem aux64030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64030 (by decide)]
  rfl

theorem aux64031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64031 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64031 (by decide)]
  rfl

theorem aux64032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64032 (by decide)]
  rfl

theorem aux64033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64033 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64033 (by decide)]
  rfl

theorem aux64034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64034 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64034 (by decide)]
  rfl

theorem aux64035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64035 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64035 (by decide)]
  rfl

theorem aux64036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64036 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64036 (by decide)]
  rfl

theorem aux64037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64037 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64037 (by decide)]
  rfl

theorem aux64038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64038 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64038 (by decide)]
  rfl

theorem aux64039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64039 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64039 (by decide)]
  rfl

theorem aux64040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64040 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64040 (by decide)]
  rfl

theorem aux64041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64041 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64041 (by decide)]
  rfl

theorem aux64042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64042 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64042 (by decide)]
  rfl

theorem aux64043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64043 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64043 (by decide)]
  rfl

theorem aux64044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64044 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64044 (by decide)]
  rfl

theorem aux64045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64045 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64045 (by decide)]
  rfl

theorem aux64046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64046 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64046 (by decide)]
  rfl

theorem aux64047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64047 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64047 (by decide)]
  rfl

theorem aux64048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64048 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_23 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64048 (by decide)]
  rfl

theorem aux64049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64049 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64049 (by decide)]
  rfl

theorem aux64050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64050 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64050 (by decide)]
  rfl

theorem aux64051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64051 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64051 (by decide)]
  rfl

theorem aux64052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64052 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64052 (by decide)]
  rfl

theorem aux64053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64053 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64053 (by decide)]
  rfl

theorem aux64054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64054 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64054 (by decide)]
  rfl

theorem aux64055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64055 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64055 (by decide)]
  rfl

theorem aux64056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64056 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64056 (by decide)]
  rfl

theorem aux64057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64057 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64057 (by decide)]
  rfl

theorem aux64058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64058 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64058 (by decide)]
  rfl

theorem aux64059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64059 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64059 (by decide)]
  rfl

theorem aux64060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64060 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64060 (by decide)]
  rfl

theorem aux64061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64061 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64061 (by decide)]
  rfl

theorem aux64062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64062 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64062 (by decide)]
  rfl

theorem aux64063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64063 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64063 (by decide)]
  rfl

theorem aux64064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64064 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64064 (by decide)]
  rfl

theorem aux64065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64065 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64065 (by decide)]
  rfl

theorem aux64066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64066 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64066 (by decide)]
  rfl

theorem aux64067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64067 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64067 (by decide)]
  rfl

theorem aux64068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64068 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64068 (by decide)]
  rfl

theorem aux64069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64069 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64069 (by decide)]
  rfl

theorem aux64070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64070 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64070 (by decide)]
  rfl

theorem aux64071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64071 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64071 (by decide)]
  rfl

theorem aux64072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64072 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64072 (by decide)]
  rfl

theorem aux64073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64073 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64073 (by decide)]
  rfl

theorem aux64074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64074 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64074 (by decide)]
  rfl

theorem aux64075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64075 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64075 (by decide)]
  rfl

theorem aux64076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64076 (by decide)]
  rfl

theorem aux64077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64077 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64077 (by decide)]
  rfl

theorem aux64078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64078 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64078 (by decide)]
  rfl

theorem aux64079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64079 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64079 (by decide)]
  rfl

theorem aux64080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64080 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64080 (by decide)]
  rfl

theorem aux64081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64081 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64081 (by decide)]
  rfl

theorem aux64082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64082 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64082 (by decide)]
  rfl

theorem aux64083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64083 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64083 (by decide)]
  rfl

theorem aux64084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64084 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64084 (by decide)]
  rfl

theorem aux64085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64085 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64085 (by decide)]
  rfl

theorem aux64086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64086 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64086 (by decide)]
  rfl

theorem aux64087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64087 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64087 (by decide)]
  rfl

theorem aux64088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64088 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64088 (by decide)]
  rfl

theorem aux64089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64089 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64089 (by decide)]
  rfl

theorem aux64090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64090 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64090 (by decide)]
  rfl

theorem aux64091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64091 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64091 (by decide)]
  rfl

theorem aux64092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64092 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64092 (by decide)]
  rfl

theorem aux64093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64093 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64093 (by decide)]
  rfl

theorem aux64094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64094 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64094 (by decide)]
  rfl

theorem aux64095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64095 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64095 (by decide)]
  rfl

theorem aux64096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64096 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64096 (by decide)]
  rfl

theorem aux64097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64097 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64097 (by decide)]
  rfl

theorem aux64098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64098 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64098 (by decide)]
  rfl

theorem aux64099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64099 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64099 (by decide)]
  rfl

theorem aux64100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64100 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64100 (by decide)]
  rfl

theorem aux64101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64101 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64101 (by decide)]
  rfl

theorem aux64102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64102 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64102 (by decide)]
  rfl

theorem aux64103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64103 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64103 (by decide)]
  rfl

theorem aux64104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64104 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 2]) pair_29 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64104 (by decide)]
  rfl

theorem aux64481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64481 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64481 (by decide)]
  rfl

theorem aux64482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64482 (by decide)]
  rfl

theorem aux64483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64483 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64483 (by decide)]
  rfl

theorem aux64484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64484 (by decide)]
  rfl

theorem aux64485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64485 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64485 (by decide)]
  rfl

theorem aux64486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64486 (by decide)]
  rfl

theorem aux64487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64487 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64487 (by decide)]
  rfl

theorem aux64488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64488 (by decide)]
  rfl

theorem aux64489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64489 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64489 (by decide)]
  rfl

theorem aux64490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64490 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64490 (by decide)]
  rfl

theorem aux64491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64491 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64491 (by decide)]
  rfl

theorem aux64492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64492 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64492 (by decide)]
  rfl

theorem aux64493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64493 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64493 (by decide)]
  rfl

theorem aux64494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64494 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64494 (by decide)]
  rfl

theorem aux64495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64495 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64495 (by decide)]
  rfl

theorem aux64496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64496 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64496 (by decide)]
  rfl

theorem aux64497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64497 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64497 (by decide)]
  rfl

theorem aux64498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64498 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64498 (by decide)]
  rfl

theorem aux64499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64499 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64499 (by decide)]
  rfl

theorem aux64500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64500 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64500 (by decide)]
  rfl

theorem aux64501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64501 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64501 (by decide)]
  rfl

theorem aux64502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64502 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64502 (by decide)]
  rfl

theorem aux64503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64503 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64503 (by decide)]
  rfl

theorem aux64504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64504 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64504 (by decide)]
  rfl

theorem aux64505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64505 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64505 (by decide)]
  rfl

theorem aux64506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64506 (by decide)]
  rfl

theorem aux64507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64507 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64507 (by decide)]
  rfl

theorem aux64508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64508 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64508 (by decide)]
  rfl

theorem aux64509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64509 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64509 (by decide)]
  rfl

theorem aux64510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64510 (by decide)]
  rfl

theorem aux64511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64511 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64511 (by decide)]
  rfl

theorem aux64512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64512 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64512 (by decide)]
  rfl

theorem aux64513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64513 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64513 (by decide)]
  rfl

theorem aux64514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64514 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64514 (by decide)]
  rfl

theorem aux64515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64515 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64515 (by decide)]
  rfl

theorem aux64516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64516 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64516 (by decide)]
  rfl

theorem aux64517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64517 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64517 (by decide)]
  rfl

theorem aux64518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64518 (by decide)]
  rfl

theorem aux64519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64519 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64519 (by decide)]
  rfl

theorem aux64520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64520 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64520 (by decide)]
  rfl

theorem aux64521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64521 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64521 (by decide)]
  rfl

theorem aux64522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64522 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64522 (by decide)]
  rfl

theorem aux64523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64523 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64523 (by decide)]
  rfl

theorem aux64524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64524 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64524 (by decide)]
  rfl

theorem aux64525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64525 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64525 (by decide)]
  rfl

theorem aux64526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64526 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64526 (by decide)]
  rfl

theorem aux64527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64527 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64527 (by decide)]
  rfl

theorem aux64528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64528 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64528 (by decide)]
  rfl

theorem aux64529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64529 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64529 (by decide)]
  rfl

theorem aux64530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64530 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64530 (by decide)]
  rfl

theorem aux64531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64531 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64531 (by decide)]
  rfl

theorem aux64532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64532 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64532 (by decide)]
  rfl

theorem aux64533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64533 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64533 (by decide)]
  rfl

theorem aux64534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64534 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64534 (by decide)]
  rfl

theorem aux64535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64535 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64535 (by decide)]
  rfl

theorem aux64536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64536 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64536 (by decide)]
  rfl

theorem aux64537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64537 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64537 (by decide)]
  rfl

theorem aux64538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64538 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64538 (by decide)]
  rfl

theorem aux64539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64539 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64539 (by decide)]
  rfl

theorem aux64540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64540 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64540 (by decide)]
  rfl

theorem aux64541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64541 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64541 (by decide)]
  rfl

theorem aux64542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64542 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64542 (by decide)]
  rfl

theorem aux64543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64543 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64543 (by decide)]
  rfl

theorem aux64544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64544 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64544 (by decide)]
  rfl

theorem aux64545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64545 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64545 (by decide)]
  rfl

theorem aux64546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64546 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64546 (by decide)]
  rfl

theorem aux64547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64547 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64547 (by decide)]
  rfl

theorem aux64548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64548 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64548 (by decide)]
  rfl

theorem aux64549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64549 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64549 (by decide)]
  rfl

theorem aux64550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64550 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64550 (by decide)]
  rfl

theorem aux64551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64551 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64551 (by decide)]
  rfl

theorem aux64552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64552 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64552 (by decide)]
  rfl

theorem aux64553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64553 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64553 (by decide)]
  rfl

theorem aux64554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64554 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64554 (by decide)]
  rfl

theorem aux64555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64555 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64555 (by decide)]
  rfl

theorem aux64556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64556 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64556 (by decide)]
  rfl

theorem aux64557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64557 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64557 (by decide)]
  rfl

theorem aux64558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64558 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64558 (by decide)]
  rfl

theorem aux64559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64559 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64559 (by decide)]
  rfl

theorem aux64560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64560 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64560 (by decide)]
  rfl

theorem aux64561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64561 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64561 (by decide)]
  rfl

theorem aux64562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64562 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64562 (by decide)]
  rfl

theorem aux64563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64563 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64563 (by decide)]
  rfl

theorem aux64564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64564 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64564 (by decide)]
  rfl

theorem aux64565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64565 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64565 (by decide)]
  rfl

theorem aux64566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64566 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64566 (by decide)]
  rfl

theorem aux64567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64567 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64567 (by decide)]
  rfl

theorem aux64568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64568 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64568 (by decide)]
  rfl

theorem aux64569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64569 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64569 (by decide)]
  rfl

theorem aux64570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64570 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64570 (by decide)]
  rfl

theorem aux64571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64571 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64571 (by decide)]
  rfl

theorem aux64572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64572 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64572 (by decide)]
  rfl

theorem aux64573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64573 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64573 (by decide)]
  rfl

theorem aux64574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64574 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64574 (by decide)]
  rfl

theorem aux64575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64575 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64575 (by decide)]
  rfl

theorem aux64576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64576 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64576 (by decide)]
  rfl

theorem aux64577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64577 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64577 (by decide)]
  rfl

theorem aux64578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64578 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_30 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64578 (by decide)]
  rfl

theorem aux64579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64579 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64579 (by decide)]
  rfl

theorem aux64580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64580 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64580 (by decide)]
  rfl

theorem aux64581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64581 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64581 (by decide)]
  rfl

theorem aux64582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64582 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64582 (by decide)]
  rfl

theorem aux64583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64583 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64583 (by decide)]
  rfl

theorem aux64584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64584 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64584 (by decide)]
  rfl

theorem aux64585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64585 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64585 (by decide)]
  rfl

theorem aux64586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64586 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64586 (by decide)]
  rfl

theorem aux64587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64587 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64587 (by decide)]
  rfl

theorem aux64588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64588 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64588 (by decide)]
  rfl

theorem aux64589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64589 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64589 (by decide)]
  rfl

theorem aux64590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64590 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64590 (by decide)]
  rfl

theorem aux64591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64591 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64591 (by decide)]
  rfl

theorem aux64592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64592 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64592 (by decide)]
  rfl

theorem aux64593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64593 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64593 (by decide)]
  rfl

theorem aux64594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64594 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64594 (by decide)]
  rfl

theorem aux64595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64595 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64595 (by decide)]
  rfl

theorem aux64596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64596 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64596 (by decide)]
  rfl

theorem aux64597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64597 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64597 (by decide)]
  rfl

theorem aux64598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64598 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64598 (by decide)]
  rfl

theorem aux64599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64599 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64599 (by decide)]
  rfl

theorem aux64600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64600 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64600 (by decide)]
  rfl

theorem aux64601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64601 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64601 (by decide)]
  rfl

theorem aux64602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64602 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64602 (by decide)]
  rfl

theorem aux64603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64603 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64603 (by decide)]
  rfl

theorem aux64604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64604 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64604 (by decide)]
  rfl

theorem aux64605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64605 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64605 (by decide)]
  rfl

theorem aux64606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64606 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64606 (by decide)]
  rfl

theorem aux64607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64607 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64607 (by decide)]
  rfl

theorem aux64608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64608 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64608 (by decide)]
  rfl

theorem aux64609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64609 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64609 (by decide)]
  rfl

theorem aux64610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64610 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64610 (by decide)]
  rfl

theorem aux64611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64611 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64611 (by decide)]
  rfl

theorem aux64612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64612 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64612 (by decide)]
  rfl

theorem aux64613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64613 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64613 (by decide)]
  rfl

theorem aux64614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64614 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64614 (by decide)]
  rfl

theorem aux64615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64615 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64615 (by decide)]
  rfl

theorem aux64616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64616 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64616 (by decide)]
  rfl

theorem aux64617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64617 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64617 (by decide)]
  rfl

theorem aux64618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64618 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64618 (by decide)]
  rfl

theorem aux64619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64619 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64619 (by decide)]
  rfl

theorem aux64620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64620 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64620 (by decide)]
  rfl

theorem aux64621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64621 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64621 (by decide)]
  rfl

theorem aux64622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64622 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64622 (by decide)]
  rfl

theorem aux64623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64623 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64623 (by decide)]
  rfl

theorem aux64624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64624 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64624 (by decide)]
  rfl

theorem aux64625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64625 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64625 (by decide)]
  rfl

theorem aux64626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64626 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64626 (by decide)]
  rfl

theorem aux64627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64627 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64627 (by decide)]
  rfl

theorem aux64628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64628 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64628 (by decide)]
  rfl

theorem aux64629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64629 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64629 (by decide)]
  rfl

theorem aux64630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64630 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64630 (by decide)]
  rfl

theorem aux64631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64631 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64631 (by decide)]
  rfl

theorem aux64632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64632 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64632 (by decide)]
  rfl

theorem aux64633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64633 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64633 (by decide)]
  rfl

theorem aux64634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64634 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 3, 3]) pair_25 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64634 (by decide)]
  rfl

theorem aux64841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64841 (by decide)]
  rfl

theorem aux64843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64843 (by decide)]
  rfl

theorem aux64845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64845 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64845 (by decide)]
  rfl

theorem aux64847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64847 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64847 (by decide)]
  rfl

theorem aux64849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64849 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64849 (by decide)]
  rfl

theorem aux64851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64851 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64851 (by decide)]
  rfl

theorem aux64853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64853 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64853 (by decide)]
  rfl

theorem aux64855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64855 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64855 (by decide)]
  rfl

theorem aux64857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64857 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64857 (by decide)]
  rfl

theorem aux64859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64859 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64859 (by decide)]
  rfl

theorem aux64861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64861 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64861 (by decide)]
  rfl

theorem aux64863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64863 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64863 (by decide)]
  rfl

theorem aux64865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64865 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64865 (by decide)]
  rfl

theorem aux64867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64867 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64867 (by decide)]
  rfl

theorem aux64869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64869 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64869 (by decide)]
  rfl

theorem aux64871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64871 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64871 (by decide)]
  rfl

theorem aux64873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64873 (by decide)]
  rfl

theorem aux64875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64875 (by decide)]
  rfl

theorem aux64877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64877 (by decide)]
  rfl

theorem aux64879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64879 (by decide)]
  rfl

theorem aux64881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64881 (by decide)]
  rfl

theorem aux64883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64883 (by decide)]
  rfl

theorem aux64885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64885 (by decide)]
  rfl

theorem aux64887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64887 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64887 (by decide)]
  rfl

theorem aux64889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64889 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64889 (by decide)]
  rfl

theorem aux64891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64891 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64891 (by decide)]
  rfl

theorem aux64893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64893 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64893 (by decide)]
  rfl

theorem aux64895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 64895 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 3, 4]) pair_26 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 64895 (by decide)]
  rfl

theorem aux65311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65311 (by decide)]
  rfl

theorem aux65312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65312 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65312 (by decide)]
  rfl

theorem aux65313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65313 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65313 (by decide)]
  rfl

theorem aux65314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65314 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65314 (by decide)]
  rfl

theorem aux65315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65315 (by decide)]
  rfl

theorem aux65316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65316 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65316 (by decide)]
  rfl

theorem aux65317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65317 (by decide)]
  rfl

theorem aux65318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65318 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65318 (by decide)]
  rfl

theorem aux65319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65319 (by decide)]
  rfl

theorem aux65320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65320 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65320 (by decide)]
  rfl

theorem aux65321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65321 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65321 (by decide)]
  rfl

theorem aux65322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65322 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65322 (by decide)]
  rfl

theorem aux65323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65323 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65323 (by decide)]
  rfl

theorem aux65324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65324 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65324 (by decide)]
  rfl

theorem aux65325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65325 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65325 (by decide)]
  rfl

theorem aux65326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65326 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65326 (by decide)]
  rfl

theorem aux65327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65327 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65327 (by decide)]
  rfl

theorem aux65328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65328 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65328 (by decide)]
  rfl

theorem aux65329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65329 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65329 (by decide)]
  rfl

theorem aux65330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65330 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65330 (by decide)]
  rfl

theorem aux65331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65331 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65331 (by decide)]
  rfl

theorem aux65332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65332 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65332 (by decide)]
  rfl

theorem aux65333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65333 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65333 (by decide)]
  rfl

theorem aux65334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65334 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65334 (by decide)]
  rfl

theorem aux65335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65335 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65335 (by decide)]
  rfl

theorem aux65336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65336 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65336 (by decide)]
  rfl

theorem aux65337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65337 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65337 (by decide)]
  rfl

theorem aux65338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65338 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65338 (by decide)]
  rfl

theorem aux65339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65339 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65339 (by decide)]
  rfl

theorem aux65340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65340 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65340 (by decide)]
  rfl

theorem aux65341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65341 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65341 (by decide)]
  rfl

theorem aux65342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65342 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65342 (by decide)]
  rfl

theorem aux65343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65343 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65343 (by decide)]
  rfl

theorem aux65344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65344 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65344 (by decide)]
  rfl

theorem aux65345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65345 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65345 (by decide)]
  rfl

theorem aux65346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65346 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65346 (by decide)]
  rfl

theorem aux65347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65347 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65347 (by decide)]
  rfl

theorem aux65348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65348 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65348 (by decide)]
  rfl

theorem aux65349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65349 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65349 (by decide)]
  rfl

theorem aux65350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65350 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65350 (by decide)]
  rfl

theorem aux65351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65351 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65351 (by decide)]
  rfl

theorem aux65352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65352 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65352 (by decide)]
  rfl

theorem aux65353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65353 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65353 (by decide)]
  rfl

theorem aux65354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65354 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65354 (by decide)]
  rfl

theorem aux65355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65355 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65355 (by decide)]
  rfl

theorem aux65356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65356 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65356 (by decide)]
  rfl

theorem aux65357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65357 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65357 (by decide)]
  rfl

theorem aux65358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65358 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65358 (by decide)]
  rfl

theorem aux65359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65359 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65359 (by decide)]
  rfl

theorem aux65360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65360 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65360 (by decide)]
  rfl

theorem aux65361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65361 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65361 (by decide)]
  rfl

theorem aux65362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65362 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65362 (by decide)]
  rfl

theorem aux65363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65363 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65363 (by decide)]
  rfl

theorem aux65364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65364 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65364 (by decide)]
  rfl

theorem aux65365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65365 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65365 (by decide)]
  rfl

theorem aux65366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65366 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_50 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65366 (by decide)]
  rfl

theorem aux65507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65507 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65507 (by decide)]
  rfl

theorem aux65509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65509 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65509 (by decide)]
  rfl

theorem aux65511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65511 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65511 (by decide)]
  rfl

theorem aux65513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65513 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65513 (by decide)]
  rfl

theorem aux65515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65515 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65515 (by decide)]
  rfl

theorem aux65517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65517 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65517 (by decide)]
  rfl

theorem aux65519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65519 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65519 (by decide)]
  rfl

theorem aux65521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65521 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65521 (by decide)]
  rfl

theorem aux65523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65523 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65523 (by decide)]
  rfl

theorem aux65525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65525 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65525 (by decide)]
  rfl

theorem aux65527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65527 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65527 (by decide)]
  rfl

theorem aux65529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65529 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65529 (by decide)]
  rfl

theorem aux65531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65531 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65531 (by decide)]
  rfl

theorem aux65533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65533 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65533 (by decide)]
  rfl

theorem aux65535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65535 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65535 (by decide)]
  rfl

theorem aux65537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65537 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65537 (by decide)]
  rfl

theorem aux65539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65539 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65539 (by decide)]
  rfl

theorem aux65541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65541 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65541 (by decide)]
  rfl

theorem aux65543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65543 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65543 (by decide)]
  rfl

theorem aux65545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65545 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65545 (by decide)]
  rfl

theorem aux65547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65547 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65547 (by decide)]
  rfl

theorem aux65549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65549 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65549 (by decide)]
  rfl

theorem aux65551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65551 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65551 (by decide)]
  rfl

theorem aux65553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65553 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139329) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139329) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65553 (by decide)]
  rfl

theorem aux65555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65555 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65555 (by decide)]
  rfl

theorem aux65557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65557 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65557 (by decide)]
  rfl

theorem aux65559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65559 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65559 (by decide)]
  rfl

theorem aux65561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65561 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 2]) pair_31 (PairedIndex.edgeSet 139265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139265) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65561 (by decide)]
  rfl

theorem aux65781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65781 (by decide)]
  rfl

theorem aux65782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65782 (by decide)]
  rfl

theorem aux65783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65783 (by decide)]
  rfl

theorem aux65784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65784 (by decide)]
  rfl

theorem aux65785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65785 (by decide)]
  rfl

theorem aux65786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65786 (by decide)]
  rfl

theorem aux65787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65787 (by decide)]
  rfl

theorem aux65788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65788 (by decide)]
  rfl

theorem aux65789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65789 (by decide)]
  rfl

theorem aux65790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65790 (by decide)]
  rfl

theorem aux65791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65791 (by decide)]
  rfl

theorem aux65792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65792 (by decide)]
  rfl

theorem aux65793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65793 (by decide)]
  rfl

theorem aux65794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65794 (by decide)]
  rfl

theorem aux65795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65795 (by decide)]
  rfl

theorem aux65796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65796 (by decide)]
  rfl

theorem aux65797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65797 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65797 (by decide)]
  rfl

theorem aux65798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65798 (by decide)]
  rfl

theorem aux65799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65799 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65799 (by decide)]
  rfl

theorem aux65800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65800 (by decide)]
  rfl

theorem aux65801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65801 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65801 (by decide)]
  rfl

theorem aux65802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65802 (by decide)]
  rfl

theorem aux65803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65803 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65803 (by decide)]
  rfl

theorem aux65804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65804 (by decide)]
  rfl

theorem aux65805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65805 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65805 (by decide)]
  rfl

theorem aux65806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65806 (by decide)]
  rfl

theorem aux65807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65807 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65807 (by decide)]
  rfl

theorem aux65808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65808 (by decide)]
  rfl

theorem aux65809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65809 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65809 (by decide)]
  rfl

theorem aux65810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65810 (by decide)]
  rfl

theorem aux65811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65811 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65811 (by decide)]
  rfl

theorem aux65812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65812 (by decide)]
  rfl

theorem aux65813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65813 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65813 (by decide)]
  rfl

theorem aux65814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65814 (by decide)]
  rfl

theorem aux65815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65815 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65815 (by decide)]
  rfl

theorem aux65816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65816 (by decide)]
  rfl

theorem aux65817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65817 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65817 (by decide)]
  rfl

theorem aux65818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65818 (by decide)]
  rfl

theorem aux65819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65819 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65819 (by decide)]
  rfl

theorem aux65820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65820 (by decide)]
  rfl

theorem aux65821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65821 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65821 (by decide)]
  rfl

theorem aux65822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65822 (by decide)]
  rfl

theorem aux65823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65823 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65823 (by decide)]
  rfl

theorem aux65824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65824 (by decide)]
  rfl

theorem aux65825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65825 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65825 (by decide)]
  rfl

theorem aux65826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65826 (by decide)]
  rfl

theorem aux65827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65827 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65827 (by decide)]
  rfl

theorem aux65828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65828 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65828 (by decide)]
  rfl

theorem aux65829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65829 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65829 (by decide)]
  rfl

theorem aux65830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65830 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65830 (by decide)]
  rfl

theorem aux65831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65831 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65831 (by decide)]
  rfl

theorem aux65832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65832 (by decide)]
  rfl

theorem aux65833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65833 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65833 (by decide)]
  rfl

theorem aux65834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65834 (by decide)]
  rfl

theorem aux65835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65835 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65835 (by decide)]
  rfl

theorem aux65836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_37 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65836 (by decide)]
  rfl

theorem aux65978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65978 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65978 (by decide)]
  rfl

theorem aux65980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65980 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65980 (by decide)]
  rfl

theorem aux65982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65982 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65982 (by decide)]
  rfl

theorem aux65984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65984 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65984 (by decide)]
  rfl

theorem aux65986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65986 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65986 (by decide)]
  rfl

theorem aux65988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65988 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65988 (by decide)]
  rfl

theorem aux65990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65990 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65990 (by decide)]
  rfl

theorem aux65992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65992 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65992 (by decide)]
  rfl

theorem aux65994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65994 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65994 (by decide)]
  rfl

theorem aux65996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65996 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65996 (by decide)]
  rfl

theorem aux65998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 65998 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 65998 (by decide)]
  rfl

theorem aux66000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66000 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66000 (by decide)]
  rfl

theorem aux66002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66002 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66002 (by decide)]
  rfl

theorem aux66004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66004 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66004 (by decide)]
  rfl

theorem aux66006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66006 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66006 (by decide)]
  rfl

theorem aux66008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66008 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266240) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66008 (by decide)]
  rfl

theorem aux66010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66010 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66010 (by decide)]
  rfl

theorem aux66012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66012 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266432) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266432) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66012 (by decide)]
  rfl

theorem aux66014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66014 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66014 (by decide)]
  rfl

theorem aux66016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66016 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266369) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66016 (by decide)]
  rfl

theorem aux66018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66018 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66018 (by decide)]
  rfl

theorem aux66020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66020 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266368) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66020 (by decide)]
  rfl

theorem aux66022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66022 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66022 (by decide)]
  rfl

theorem aux66024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66024 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66024 (by decide)]
  rfl

theorem aux66026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66026 (by decide)]
  rfl

theorem aux66028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66028 (by decide)]
  rfl

theorem aux66030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66030 (by decide)]
  rfl

theorem aux66032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 3]) pair_32 (PairedIndex.edgeSet 266241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 266241) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66032 (by decide)]
  rfl

theorem aux66273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66273 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66273 (by decide)]
  rfl

theorem aux66275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66275 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66275 (by decide)]
  rfl

theorem aux66277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66277 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66277 (by decide)]
  rfl

theorem aux66279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66279 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66279 (by decide)]
  rfl

theorem aux66281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66281 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66281 (by decide)]
  rfl

theorem aux66283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66283 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66283 (by decide)]
  rfl

theorem aux66285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66285 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66285 (by decide)]
  rfl

theorem aux66287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66287 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66287 (by decide)]
  rfl

theorem aux66289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66289 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66289 (by decide)]
  rfl

theorem aux66291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66291 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66291 (by decide)]
  rfl

theorem aux66293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66293 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66293 (by decide)]
  rfl

theorem aux66295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66295 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66295 (by decide)]
  rfl

theorem aux66297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66297 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66297 (by decide)]
  rfl

theorem aux66299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66299 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66299 (by decide)]
  rfl

theorem aux66301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66301 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66301 (by decide)]
  rfl

theorem aux66303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66303 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66303 (by decide)]
  rfl

theorem aux66305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66305 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66305 (by decide)]
  rfl

theorem aux66307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66307 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66307 (by decide)]
  rfl

theorem aux66309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66309 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66309 (by decide)]
  rfl

theorem aux66311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66311 (by decide)]
  rfl

theorem aux66313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66313 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66313 (by decide)]
  rfl

theorem aux66315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66315 (by decide)]
  rfl

theorem aux66317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66317 (by decide)]
  rfl

theorem aux66319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66319 (by decide)]
  rfl

theorem aux66321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66321 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66321 (by decide)]
  rfl

theorem aux66323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66323 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66323 (by decide)]
  rfl

theorem aux66325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66325 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66325 (by decide)]
  rfl

theorem aux66327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66327 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66327 (by decide)]
  rfl

theorem aux66329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66329 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66329 (by decide)]
  rfl

theorem aux66331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66331 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66331 (by decide)]
  rfl

theorem aux66333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66333 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66333 (by decide)]
  rfl

theorem aux66335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66335 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66335 (by decide)]
  rfl

theorem aux66337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66337 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66337 (by decide)]
  rfl

theorem aux66339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66339 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66339 (by decide)]
  rfl

theorem aux66341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66341 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66341 (by decide)]
  rfl

theorem aux66343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66343 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66343 (by decide)]
  rfl

theorem aux66345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66345 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66345 (by decide)]
  rfl

theorem aux66347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66347 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66347 (by decide)]
  rfl

theorem aux66349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66349 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66349 (by decide)]
  rfl

theorem aux66351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66351 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66351 (by decide)]
  rfl

theorem aux66353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66353 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66353 (by decide)]
  rfl

theorem aux66355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66355 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66355 (by decide)]
  rfl

theorem aux66357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66357 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66357 (by decide)]
  rfl

theorem aux66359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66359 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66359 (by decide)]
  rfl

theorem aux66361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66361 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66361 (by decide)]
  rfl

theorem aux66363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66363 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66363 (by decide)]
  rfl

theorem aux66365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66365 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66365 (by decide)]
  rfl

theorem aux66367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66367 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66367 (by decide)]
  rfl

theorem aux66369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66369 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_32 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66369 (by decide)]
  rfl

theorem aux66378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66378 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66378 (by decide)]
  rfl

theorem aux66380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66380 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66380 (by decide)]
  rfl

theorem aux66382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66382 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66382 (by decide)]
  rfl

theorem aux66384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66384 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66384 (by decide)]
  rfl

theorem aux66386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66386 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66386 (by decide)]
  rfl

theorem aux66388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66388 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66388 (by decide)]
  rfl

theorem aux66390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66390 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66390 (by decide)]
  rfl

theorem aux66392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66392 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66392 (by decide)]
  rfl

theorem aux66394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66394 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66394 (by decide)]
  rfl

theorem aux66396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66396 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66396 (by decide)]
  rfl

theorem aux66398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66398 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66398 (by decide)]
  rfl

theorem aux66400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66400 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66400 (by decide)]
  rfl

theorem aux66402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66402 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66402 (by decide)]
  rfl

theorem aux66404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66404 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66404 (by decide)]
  rfl

theorem aux66406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66406 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66406 (by decide)]
  rfl

theorem aux66408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66408 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66408 (by decide)]
  rfl

theorem aux66410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66410 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66410 (by decide)]
  rfl

theorem aux66412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66412 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66412 (by decide)]
  rfl

theorem aux66414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66414 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66414 (by decide)]
  rfl

theorem aux66416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66416 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66416 (by decide)]
  rfl

theorem aux66418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66418 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66418 (by decide)]
  rfl

theorem aux66420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66420 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66420 (by decide)]
  rfl

theorem aux66422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66422 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66422 (by decide)]
  rfl

theorem aux66424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66424 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66424 (by decide)]
  rfl

theorem aux66426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66426 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66426 (by decide)]
  rfl

theorem aux66428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66428 (by decide)]
  rfl

theorem aux66430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66430 (by decide)]
  rfl

theorem aux66432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_26 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66432 (by decide)]
  rfl

theorem aux66433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66433 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66433 (by decide)]
  rfl

theorem aux66434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66434 (by decide)]
  rfl

theorem aux66435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66435 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66435 (by decide)]
  rfl

theorem aux66436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66436 (by decide)]
  rfl

theorem aux66437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66437 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66437 (by decide)]
  rfl

theorem aux66438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66438 (by decide)]
  rfl

theorem aux66439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66439 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66439 (by decide)]
  rfl

theorem aux66440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66440 (by decide)]
  rfl

theorem aux66441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66441 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66441 (by decide)]
  rfl

theorem aux66442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66442 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66442 (by decide)]
  rfl

theorem aux66443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66443 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66443 (by decide)]
  rfl

theorem aux66444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66444 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66444 (by decide)]
  rfl

theorem aux66445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66445 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66445 (by decide)]
  rfl

theorem aux66446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66446 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66446 (by decide)]
  rfl

theorem aux66447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66447 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66447 (by decide)]
  rfl

theorem aux66448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66448 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66448 (by decide)]
  rfl

theorem aux66449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66449 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66449 (by decide)]
  rfl

theorem aux66450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66450 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66450 (by decide)]
  rfl

theorem aux66451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66451 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66451 (by decide)]
  rfl

theorem aux66452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66452 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66452 (by decide)]
  rfl

theorem aux66453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66453 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66453 (by decide)]
  rfl

theorem aux66454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66454 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66454 (by decide)]
  rfl

theorem aux66455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66455 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66455 (by decide)]
  rfl

theorem aux66456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66456 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66456 (by decide)]
  rfl

theorem aux66457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66457 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66457 (by decide)]
  rfl

theorem aux66458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66458 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66458 (by decide)]
  rfl

theorem aux66459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66459 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66459 (by decide)]
  rfl

theorem aux66460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66460 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66460 (by decide)]
  rfl

theorem aux66461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66461 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66461 (by decide)]
  rfl

theorem aux66462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66462 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66462 (by decide)]
  rfl

theorem aux66463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66463 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66463 (by decide)]
  rfl

theorem aux66464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66464 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66464 (by decide)]
  rfl

theorem aux66465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66465 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66465 (by decide)]
  rfl

theorem aux66466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66466 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66466 (by decide)]
  rfl

theorem aux66467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66467 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66467 (by decide)]
  rfl

theorem aux66468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66468 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66468 (by decide)]
  rfl

theorem aux66469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66469 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66469 (by decide)]
  rfl

theorem aux66470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66470 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66470 (by decide)]
  rfl

theorem aux66471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66471 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66471 (by decide)]
  rfl

theorem aux66472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66472 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66472 (by decide)]
  rfl

theorem aux66473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66473 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66473 (by decide)]
  rfl

theorem aux66474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66474 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66474 (by decide)]
  rfl

theorem aux66475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66475 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66475 (by decide)]
  rfl

theorem aux66476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66476 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66476 (by decide)]
  rfl

theorem aux66477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66477 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66477 (by decide)]
  rfl

theorem aux66478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66478 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66478 (by decide)]
  rfl

theorem aux66479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66479 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66479 (by decide)]
  rfl

theorem aux66480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66480 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66480 (by decide)]
  rfl

theorem aux66481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66481 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66481 (by decide)]
  rfl

theorem aux66482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66482 (by decide)]
  rfl

theorem aux66483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66483 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66483 (by decide)]
  rfl

theorem aux66484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66484 (by decide)]
  rfl

theorem aux66485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66485 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66485 (by decide)]
  rfl

theorem aux66486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66486 (by decide)]
  rfl

theorem aux66487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66487 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66487 (by decide)]
  rfl

theorem aux66488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 66488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 1, 4, 4]) pair_27 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 66488 (by decide)]
  rfl

theorem aux68478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68478 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68478 (by decide)]
  rfl

theorem aux68480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68480 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68480 (by decide)]
  rfl

theorem aux68482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68482 (by decide)]
  rfl

theorem aux68484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68484 (by decide)]
  rfl

theorem aux68486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68486 (by decide)]
  rfl

theorem aux68488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68488 (by decide)]
  rfl

theorem aux68490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68490 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68490 (by decide)]
  rfl

theorem aux68492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68492 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68492 (by decide)]
  rfl

theorem aux68494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68494 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68494 (by decide)]
  rfl

theorem aux68496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68496 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68496 (by decide)]
  rfl

theorem aux68498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68498 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68498 (by decide)]
  rfl

theorem aux68500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68500 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68500 (by decide)]
  rfl

theorem aux68502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68502 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68502 (by decide)]
  rfl

theorem aux68504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68504 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68504 (by decide)]
  rfl

theorem aux68506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68506 (by decide)]
  rfl

theorem aux68508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68508 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68508 (by decide)]
  rfl

theorem aux68510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68510 (by decide)]
  rfl

theorem aux68512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68512 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68512 (by decide)]
  rfl

theorem aux68514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68514 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68514 (by decide)]
  rfl

theorem aux68516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68516 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68516 (by decide)]
  rfl

theorem aux68518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68518 (by decide)]
  rfl

theorem aux68520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68520 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t A (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68520 (by decide)]
  rfl

theorem aux68522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68522 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1179728) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68522 (by decide)]
  rfl

theorem aux68524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68524 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1052752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68524 (by decide)]
  rfl

theorem aux68526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68526 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 1048656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68526 (by decide)]
  rfl

theorem aux68528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68528 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 135248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68528 (by decide)]
  rfl

theorem aux68530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68530 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68530 (by decide)]
  rfl

theorem aux68532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 68532 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 2, 5]) pair_58 (PairedIndex.edgeSet 4176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 68532 (by decide)]
  rfl

theorem aux69026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69026 (by decide)]
  rfl

theorem aux69028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69028 (by decide)]
  rfl

theorem aux69030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69030 (by decide)]
  rfl

theorem aux69032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69032 (by decide)]
  rfl

theorem aux69034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69034 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69034 (by decide)]
  rfl

theorem aux69036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69036 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t A (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69036 (by decide)]
  rfl

theorem aux69038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69038 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69038 (by decide)]
  rfl

theorem aux69040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69040 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69040 (by decide)]
  rfl

theorem aux69042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69042 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69042 (by decide)]
  rfl

theorem aux69044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69044 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69044 (by decide)]
  rfl

theorem aux69046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69046 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 139328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139328) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69046 (by decide)]
  rfl

theorem aux69048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 69048 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 3, 2]) pair_59 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 69048 (by decide)]
  rfl

theorem aux70217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70217 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70217 (by decide)]
  rfl

theorem aux70219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70219 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70219 (by decide)]
  rfl

theorem aux70221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70221 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70221 (by decide)]
  rfl

theorem aux70223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70223 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70223 (by decide)]
  rfl

theorem aux70225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70225 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70225 (by decide)]
  rfl

theorem aux70227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70227 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70227 (by decide)]
  rfl

theorem aux70229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70229 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70229 (by decide)]
  rfl

theorem aux70231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70231 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70231 (by decide)]
  rfl

theorem aux70233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70233 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70233 (by decide)]
  rfl

theorem aux70235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70235 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70235 (by decide)]
  rfl

theorem aux70237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70237 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70237 (by decide)]
  rfl

theorem aux70239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70239 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70239 (by decide)]
  rfl

theorem aux70241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70241 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70241 (by decide)]
  rfl

theorem aux70243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70243 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70243 (by decide)]
  rfl

theorem aux70245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70245 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70245 (by decide)]
  rfl

theorem aux70247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70247 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70247 (by decide)]
  rfl

theorem aux70249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70249 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70249 (by decide)]
  rfl

theorem aux70251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70251 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70251 (by decide)]
  rfl

theorem aux70253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70253 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70253 (by decide)]
  rfl

theorem aux70255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70255 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70255 (by decide)]
  rfl

theorem aux70257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70257 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70257 (by decide)]
  rfl

theorem aux70259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70259 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70259 (by decide)]
  rfl

theorem aux70261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70261 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70261 (by decide)]
  rfl

theorem aux70263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70263 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70263 (by decide)]
  rfl

theorem aux70265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70265 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70265 (by decide)]
  rfl

theorem aux70267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70267 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70267 (by decide)]
  rfl

theorem aux70269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70269 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70269 (by decide)]
  rfl

theorem aux70271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 70271 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 3, 5]) pair_60 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 70271 (by decide)]
  rfl

theorem aux72645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72645 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72645 (by decide)]
  rfl

theorem aux72647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72647 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72647 (by decide)]
  rfl

theorem aux72649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72649 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72649 (by decide)]
  rfl

theorem aux72651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72651 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72651 (by decide)]
  rfl

theorem aux72653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72653 (by decide)]
  rfl

theorem aux72655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72655 (by decide)]
  rfl

theorem aux72657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72657 (by decide)]
  rfl

theorem aux72659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72659 (by decide)]
  rfl

theorem aux72661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72661 (by decide)]
  rfl

theorem aux72663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72663 (by decide)]
  rfl

theorem aux72665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72665 (by decide)]
  rfl

theorem aux72667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72667 (by decide)]
  rfl

theorem aux72669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72669 (by decide)]
  rfl

theorem aux72671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72671 (by decide)]
  rfl

theorem aux72673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72673 (by decide)]
  rfl

theorem aux72675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72675 (by decide)]
  rfl

theorem aux72677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72677 (by decide)]
  rfl

theorem aux72679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72679 (by decide)]
  rfl

theorem aux72681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72681 (by decide)]
  rfl

theorem aux72683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72683 (by decide)]
  rfl

theorem aux72685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72685 (by decide)]
  rfl

theorem aux72687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72687 (by decide)]
  rfl

theorem aux72689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72689 (by decide)]
  rfl

theorem aux72691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72691 (by decide)]
  rfl

theorem aux72693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72693 (by decide)]
  rfl

theorem aux72695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72695 (by decide)]
  rfl

theorem aux72697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72697 (by decide)]
  rfl

theorem aux72699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72699 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 3]) pair_61 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72699 (by decide)]
  rfl

theorem aux72897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72897 (by decide)]
  rfl

theorem aux72899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72899 (by decide)]
  rfl

theorem aux72901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72901 (by decide)]
  rfl

theorem aux72903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72903 (by decide)]
  rfl

theorem aux72905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72905 (by decide)]
  rfl

theorem aux72907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72907 (by decide)]
  rfl

theorem aux72909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72909 (by decide)]
  rfl

theorem aux72911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72911 (by decide)]
  rfl

theorem aux72923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72923 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72923 (by decide)]
  rfl

theorem aux72925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72925 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72925 (by decide)]
  rfl

theorem aux72927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72927 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72927 (by decide)]
  rfl

theorem aux72929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72929 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72929 (by decide)]
  rfl

theorem aux72931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72931 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72931 (by decide)]
  rfl

theorem aux72933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72933 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72933 (by decide)]
  rfl

theorem aux72935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72935 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72935 (by decide)]
  rfl

theorem aux72937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72937 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72937 (by decide)]
  rfl

theorem aux72945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 72945 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 4]) pair_62 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 72945 (by decide)]
  rfl

theorem aux73250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73250 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73250 (by decide)]
  rfl

theorem aux73252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73252 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73252 (by decide)]
  rfl

theorem aux73254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73254 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73254 (by decide)]
  rfl

theorem aux73256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73256 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73256 (by decide)]
  rfl

theorem aux73258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73258 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73258 (by decide)]
  rfl

theorem aux73260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73260 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73260 (by decide)]
  rfl

theorem aux73262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73262 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73262 (by decide)]
  rfl

theorem aux73264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73264 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73264 (by decide)]
  rfl

theorem aux73266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73266 (by decide)]
  rfl

theorem aux73268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73268 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73268 (by decide)]
  rfl

theorem aux73270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73270 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73270 (by decide)]
  rfl

theorem aux73272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73272 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73272 (by decide)]
  rfl

theorem aux73274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73274 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73274 (by decide)]
  rfl

theorem aux73276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73276 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73276 (by decide)]
  rfl

theorem aux73278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73278 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73278 (by decide)]
  rfl

theorem aux73280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73280 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73280 (by decide)]
  rfl

theorem aux73282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73282 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73282 (by decide)]
  rfl

theorem aux73284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73284 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73284 (by decide)]
  rfl

theorem aux73286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73286 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73286 (by decide)]
  rfl

theorem aux73288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73288 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73288 (by decide)]
  rfl

theorem aux73290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73290 (by decide)]
  rfl

theorem aux73292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73292 (by decide)]
  rfl

theorem aux73294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73294 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73294 (by decide)]
  rfl

theorem aux73296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73296 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73296 (by decide)]
  rfl

theorem aux73298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73298 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73298 (by decide)]
  rfl

theorem aux73300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73300 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73300 (by decide)]
  rfl

theorem aux73302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73302 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73302 (by decide)]
  rfl

theorem aux73304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73304 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_63 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73304 (by decide)]
  rfl

theorem aux73305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73305 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73305 (by decide)]
  rfl

theorem aux73307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73307 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73307 (by decide)]
  rfl

theorem aux73309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73309 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73309 (by decide)]
  rfl

theorem aux73311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73311 (by decide)]
  rfl

theorem aux73313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73313 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73313 (by decide)]
  rfl

theorem aux73315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73315 (by decide)]
  rfl

theorem aux73317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73317 (by decide)]
  rfl

theorem aux73319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73319 (by decide)]
  rfl

theorem aux73321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73321 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73321 (by decide)]
  rfl

theorem aux73323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73323 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73323 (by decide)]
  rfl

theorem aux73325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73325 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73325 (by decide)]
  rfl

theorem aux73327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73327 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73327 (by decide)]
  rfl

theorem aux73329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73329 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73329 (by decide)]
  rfl

theorem aux73331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73331 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73331 (by decide)]
  rfl

theorem aux73333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73333 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73333 (by decide)]
  rfl

theorem aux73335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73335 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73335 (by decide)]
  rfl

theorem aux73337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73337 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73337 (by decide)]
  rfl

theorem aux73339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73339 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73339 (by decide)]
  rfl

theorem aux73341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73341 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73341 (by decide)]
  rfl

theorem aux73343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73343 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73343 (by decide)]
  rfl

theorem aux73345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73345 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73345 (by decide)]
  rfl

theorem aux73347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73347 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73347 (by decide)]
  rfl

theorem aux73349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73349 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73349 (by decide)]
  rfl

theorem aux73351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73351 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73351 (by decide)]
  rfl

theorem aux73353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73353 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73353 (by decide)]
  rfl

theorem aux73355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73355 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73355 (by decide)]
  rfl

theorem aux73357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73357 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73357 (by decide)]
  rfl

theorem aux73359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73359 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_64 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73359 (by decide)]
  rfl

theorem aux73537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73537 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_58 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73537 (by decide)]
  rfl

theorem aux73547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 73547 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 5, 5]) pair_58 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 73547 (by decide)]
  rfl

end Section6Pilot.Assemble102176
