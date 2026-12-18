import Section6Pilot.Attach114658
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.PairedIndex

namespace Section6Pilot.Assemble114658
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask114658 Attach114658 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def pair_0 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, true) | 2 => (1, true) | 3 => (0, false) | 4 => (1, false) | _ => (2, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 3 | (0, true) => 0 | (1, false) => 4 | (1, true) => 2 | (2, false) => 5 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_1 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (0, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 0 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_2 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (1, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 2 | (2, false) => 1 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_3 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 1 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_4 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (2, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 3 | (2, false) => 1 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_5 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (1, true) | 2 => (2, true) | 3 => (0, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 3 | (1, false) => 5 | (1, true) => 1 | (2, false) => 0 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_6 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (0, true) | 2 => (2, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 3 | (2, false) => 0 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_7 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (0, true) | 2 => (1, true) | 3 => (2, true) | 4 => (2, false) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 1 | (1, false) => 0 | (1, true) => 2 | (2, false) => 4 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_8 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (0, true) | 2 => (1, true) | 3 => (2, false) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 1 | (1, false) => 0 | (1, true) => 2 | (2, false) => 3 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_9 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (0, true) | 2 => (2, true) | 3 => (0, false) | 4 => (1, false) | _ => (2, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 3 | (0, true) => 1 | (1, false) => 4 | (1, true) => 0 | (2, false) => 5 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_10 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (0, true) | 2 => (1, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 2 | (2, false) => 0 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_11 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (0, true) | 2 => (2, true) | 3 => (2, false) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 0 | (2, false) => 3 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_12 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (2, false) | 2 => (1, true) | 3 => (0, true) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 3 | (1, false) => 0 | (1, true) => 2 | (2, false) => 1 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_13 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, true) | 1 => (2, false) | 2 => (1, true) | 3 => (0, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 3 | (1, false) => 5 | (1, true) => 2 | (2, false) => 1 | _ => 0
  left_inv := by decide
  right_inv := by decide

def pair_14 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, true) | 1 => (2, false) | 2 => (0, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 2 | (1, false) => 5 | (1, true) => 3 | (2, false) => 1 | _ => 0
  left_inv := by decide
  right_inv := by decide

def pair_15 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (1, false) | 2 => (0, true) | 3 => (2, false) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 2 | (1, false) => 1 | (1, true) => 0 | (2, false) => 3 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_16 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, false) | 2 => (1, true) | 3 => (2, true) | 4 => (2, false) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 0 | (1, false) => 1 | (1, true) => 2 | (2, false) => 4 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_17 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, false) | 2 => (1, true) | 3 => (2, false) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 0 | (1, false) => 1 | (1, true) => 2 | (2, false) => 3 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_18 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (2, true) | 2 => (1, true) | 3 => (0, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 3 | (1, false) => 5 | (1, true) => 2 | (2, false) => 0 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_19 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, true) | 2 => (2, false) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 3 | (2, false) => 2 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_20 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (1, true) | 2 => (0, true) | 3 => (2, false) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 2 | (1, false) => 0 | (1, true) => 1 | (2, false) => 3 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_21 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (1, true) | 2 => (0, true) | 3 => (2, true) | 4 => (2, false) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 2 | (1, false) => 0 | (1, true) => 1 | (2, false) => 4 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_22 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (2, false) | 2 => (2, true) | 3 => (1, true) | 4 => (0, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 4 | (1, false) => 0 | (1, true) => 3 | (2, false) => 1 | _ => 2
  left_inv := by decide
  right_inv := by decide

def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 4628 then
    if k < 1864 then
      if k < 1099 then
        if k < 783 then
          if k < 623 then
            if k < 575 then
              match k with
              | 469 => ordFull t A {0,1,3} {4,5,6} 2 6
              | 470 => ordFull t B {0,1,3} {4,5,6} 2 6
              | 471 => ordFull t A {4,5,6} {0,1,3} 2 1
              | 472 => ordFull t B {4,5,6} {0,1,3} 2 1
              | 493 => Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 495 => Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 497 => Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 499 => Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 501 => Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 503 => Paired.Projects G t A (PairedIndex.edgeSet 131096)
              | 509 => Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 511 => Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 513 => Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 515 => Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 517 => Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 519 => Paired.Projects G t A (PairedIndex.edgeSet 131089)
              | 525 => Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 527 => Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 529 => Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 531 => Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 533 => Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 541 => Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 543 => Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 545 => Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 547 => Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 549 => Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | 551 => Paired.Projects G t A (PairedIndex.edgeSet 131081)
              | 565 => Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 573 => Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | _ => False
            else
              match k with
              | 575 => Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 577 => Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 579 => Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 581 => Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 595 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 596 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 597 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 598 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 599 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 600 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 602 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 604 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 605 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 606 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 607 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 608 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096)
              | 609 => Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 610 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 611 => Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 612 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 613 => Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 614 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 615 => Paired.Projects G t A (PairedIndex.edgeSet 147480)
              | 616 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480)
              | 617 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 618 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 619 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 620 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089)
              | 621 => Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 622 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | _ => False
          else
            if k < 655 then
              match k with
              | 623 => Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 624 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 625 => Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 626 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 627 => Paired.Projects G t A (PairedIndex.edgeSet 147473)
              | 628 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473)
              | 629 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 630 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 631 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 632 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
              | 634 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 636 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 637 => Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 638 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 639 => Paired.Projects G t A (PairedIndex.edgeSet 147472)
              | 640 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472)
              | 641 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 642 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 643 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | 644 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081)
              | 645 => Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 646 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 647 => Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 648 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 649 => Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 650 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 651 => Paired.Projects G t A (PairedIndex.edgeSet 147465)
              | 652 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465)
              | 653 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 654 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | _ => False
            else
              match k with
              | 655 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 656 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080)
              | 658 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 660 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 661 => Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 662 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 663 => Paired.Projects G t A (PairedIndex.edgeSet 147464)
              | 664 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464)
              | 665 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 666 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 667 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 668 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 670 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 672 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 673 => Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 674 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 675 => Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 676 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 749 => Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 751 => Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 753 => Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 755 => Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 757 => Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 759 => Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 765 => Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 767 => Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 769 => Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 771 => Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 773 => Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 775 => Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | _ => False
        else
          if k < 1039 then
            if k < 913 then
              match k with
              | 783 => Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 791 => Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 793 => Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 795 => Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 797 => Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 799 => Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 801 => Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 807 => Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 809 => Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 817 => Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 819 => Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 839 => Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 841 => Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 843 => Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 845 => Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 849 => Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 851 => Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 859 => Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 861 => Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 863 => Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 865 => Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 869 => Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 871 => Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 893 => Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 895 => Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 897 => Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 899 => Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 903 => Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 905 => Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | _ => False
            else
              match k with
              | 913 => Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 915 => Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 917 => Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 919 => Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 923 => Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 925 => Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 1015 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1016 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1017 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 1018 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 1019 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 1020 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 1021 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 1022 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 1023 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 1024 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 1025 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 1026 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 1027 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1028 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1029 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 1030 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 1031 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 1032 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 1033 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 1034 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 1035 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 1036 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 1037 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 1038 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | _ => False
          else
            if k < 1069 then
              match k with
              | 1039 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 1040 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 1041 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 1042 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 1043 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 1044 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 1045 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 1046 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 1047 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 1048 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 1049 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 1050 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 1051 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 1052 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 1053 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 1054 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 1055 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 1056 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 1057 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 1058 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 1059 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 1060 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 1061 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 1062 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 1063 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 1064 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 1065 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 1066 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 1067 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 1068 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | _ => False
            else
              match k with
              | 1069 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 1070 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 1071 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 1072 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 1073 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 1074 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 1075 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 1076 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 1077 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 1078 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 1079 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 1080 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 1081 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 1082 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 1083 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 1084 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 1085 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 1086 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 1087 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 1088 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 1089 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 1090 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 1091 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 1092 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 1093 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 1094 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 1095 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 1096 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 1097 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 1098 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | _ => False
      else
        if k < 1616 then
          if k < 1336 then
            if k < 1164 then
              match k with
              | 1099 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1100 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1101 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 1102 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 1103 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 1104 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 1105 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 1106 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 1107 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 1108 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 1109 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 1110 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 1111 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1112 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1134 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1136 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 1138 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1140 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 1142 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 1144 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096)
              | 1146 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 1148 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480)
              | 1150 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 1152 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089)
              | 1154 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 1156 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473)
              | 1158 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 1160 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
              | 1162 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | _ => False
            else
              match k with
              | 1164 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472)
              | 1166 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 1168 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081)
              | 1170 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 1172 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465)
              | 1174 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 1176 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080)
              | 1178 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 1180 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464)
              | 1182 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1184 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 1186 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1188 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 1319 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1320 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1321 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1322 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1323 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 1324 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 1325 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 1326 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 1327 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 1328 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 1329 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 1330 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 1331 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 1332 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096)
              | 1333 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 1334 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480)
              | 1335 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | _ => False
          else
            if k < 1366 then
              match k with
              | 1336 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 1337 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 1338 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 1339 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 1340 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089)
              | 1341 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 1342 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473)
              | 1343 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 1344 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 1345 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 1346 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 1347 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 1348 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
              | 1349 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 1350 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472)
              | 1351 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 1352 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 1353 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 1354 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 1355 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | 1356 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081)
              | 1357 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 1358 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465)
              | 1359 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 1360 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 1361 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 1362 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 1363 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 1364 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080)
              | 1365 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | _ => False
            else
              match k with
              | 1366 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464)
              | 1367 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1368 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1369 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1370 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1371 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 1372 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 1373 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 1374 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 1595 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1596 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1597 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 1598 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 1599 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 1600 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 1601 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 1602 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 1603 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 1604 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 1605 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 1606 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 1607 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 1608 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 1609 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 1610 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 1611 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 1612 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 1613 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 1614 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 1615 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | _ => False
        else
          if k < 1756 then
            if k < 1726 then
              match k with
              | 1616 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 1617 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 1618 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 1619 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1620 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1621 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 1622 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 1703 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1704 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1705 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 1706 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 1707 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 1708 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 1709 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 1710 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 1711 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 1712 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 1713 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 1714 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 1715 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1716 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1717 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 1718 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 1719 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 1720 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 1721 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 1722 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 1723 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 1724 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 1725 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | _ => False
            else
              match k with
              | 1726 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 1727 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 1728 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 1729 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 1730 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 1731 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 1732 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 1733 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 1734 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 1735 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 1736 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 1737 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 1738 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 1739 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 1740 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 1741 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 1742 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 1743 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 1744 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 1745 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 1746 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 1747 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 1748 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 1749 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 1750 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 1751 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 1752 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 1753 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 1754 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 1755 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | _ => False
          else
            if k < 1786 then
              match k with
              | 1756 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 1757 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 1758 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 1759 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 1760 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 1761 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 1762 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 1763 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 1764 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 1765 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 1766 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 1767 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 1768 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 1769 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 1770 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 1771 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 1772 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 1773 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 1774 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 1775 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 1776 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 1777 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 1778 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 1779 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 1780 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 1781 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 1782 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 1783 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 1784 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 1785 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | _ => False
            else
              match k with
              | 1786 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 1787 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1788 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1789 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 1790 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 1791 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 1792 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 1793 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 1794 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 1795 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 1796 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 1797 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 1798 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 1799 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1800 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1849 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1850 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1851 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 1852 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 1853 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 1854 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 1855 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 1856 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 1857 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 1858 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 1859 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 1860 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 1861 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 1862 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 1863 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | _ => False
    else
      if k < 3791 then
        if k < 2660 then
          if k < 2549 then
            if k < 2261 then
              match k with
              | 1864 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 1865 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 1866 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 1867 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 1868 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 1869 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 1870 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 1871 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 1872 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 1873 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1874 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1875 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 1876 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 2229 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 2231 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 2233 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 2235 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 2237 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 2239 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 2241 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 2243 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 2245 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 2247 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 2249 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 2251 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | 2253 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 2255 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 2257 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 2259 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | _ => False
            else
              match k with
              | 2261 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 2263 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 2265 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 2267 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 2269 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 2271 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 2273 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 2275 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 2277 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 2279 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 2281 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 2283 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 2413 => Paired.Projects G t B (PairedIndex.edgeSet 278532)
              | 2415 => Paired.Projects G t A (PairedIndex.edgeSet 278532)
              | 2533 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 2534 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 2535 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 2536 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 2537 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 2538 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 2539 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 2540 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 2541 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 2542 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 2543 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 2544 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 2545 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 2546 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 2547 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 2548 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | _ => False
          else
            if k < 2600 then
              match k with
              | 2549 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 2550 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 2551 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 2552 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 2553 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 2554 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 2555 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 2556 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 2557 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 2558 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 2559 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 2560 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 2564 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 2566 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 2568 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 2570 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 2572 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 2574 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 2576 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 2578 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 2580 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 2582 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 2584 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 2586 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 2588 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 2590 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 2592 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 2594 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 2596 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 2598 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | _ => False
            else
              match k with
              | 2600 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 2602 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 2604 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 2606 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 2608 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 2610 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 2612 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 2614 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 2616 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 2618 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 2620 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 2622 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 2624 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 2626 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 2628 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 2630 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 2632 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 2634 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 2636 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 2638 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 2640 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 2642 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 2644 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 2646 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 2648 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 2650 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 2652 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 2654 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 2656 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 2658 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | _ => False
        else
          if k < 3515 then
            if k < 3485 then
              match k with
              | 2660 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 3457 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 3458 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 3459 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 3460 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 3461 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 3462 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 3463 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 3464 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 3465 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 3466 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 3467 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 3468 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 3469 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 3470 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 3471 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 3472 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 3473 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 3474 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 3475 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 3476 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 3477 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 3478 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 3479 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 3480 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 3481 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 3482 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 3483 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 3484 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | _ => False
            else
              match k with
              | 3485 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 3486 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 3487 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 3488 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 3489 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 3490 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 3491 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 3492 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 3493 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 3494 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 3495 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 3496 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 3497 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 3498 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 3499 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 3500 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 3501 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 3502 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 3503 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 3504 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 3505 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 3506 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 3507 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 3508 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 3509 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 3510 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 3511 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 3512 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 3513 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 3514 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | _ => False
          else
            if k < 3545 then
              match k with
              | 3515 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 3516 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 3517 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 3518 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 3519 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 3520 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 3521 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 3522 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 3523 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 3524 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 3525 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 3526 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 3527 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 3528 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 3529 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 3530 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 3531 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 3532 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 3533 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 3534 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 3535 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 3536 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 3537 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 3538 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 3539 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 3540 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 3541 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 3542 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 3543 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 3544 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | _ => False
            else
              match k with
              | 3545 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 3546 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 3547 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 3548 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 3549 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 3550 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 3551 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 3552 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 3553 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 3554 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 3771 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 3772 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 3773 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 3774 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 3775 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 3776 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 3777 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 3778 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 3779 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 3780 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 3781 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 3782 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 3783 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 3784 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 3785 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 3786 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 3787 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 3788 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 3789 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 3790 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | _ => False
      else
        if k < 4330 then
          if k < 3850 then
            if k < 3820 then
              match k with
              | 3791 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 3792 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 3793 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 3794 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 3795 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 3796 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 3797 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 3798 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 3799 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 3800 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 3801 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 3802 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 3803 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 3804 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 3805 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 3806 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 3807 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 3808 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 3809 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 3810 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 3811 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 3812 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 3813 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 3814 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 3815 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 3816 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 3817 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 3818 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 3819 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | _ => False
            else
              match k with
              | 3820 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 3821 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 3822 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 3823 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 3824 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 3825 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 3826 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 3827 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 3828 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 3829 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 3830 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 3831 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 3832 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 3833 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 3834 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 3835 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 3836 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 3837 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 3838 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 3839 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 3840 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 3841 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 3842 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 3843 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 3844 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 3845 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 3846 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 3847 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 3848 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 3849 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | _ => False
          else
            if k < 4300 then
              match k with
              | 3850 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 3851 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 3852 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 3853 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 3854 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 3855 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 3856 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 3857 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 3858 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 3859 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 3860 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 3861 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 3862 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 3863 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 3864 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 3865 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 3866 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 3867 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 3868 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 4289 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4290 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4291 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 4292 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 4293 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 4294 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 4295 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 4296 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4297 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 4298 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 4299 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | _ => False
            else
              match k with
              | 4300 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 4301 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 4302 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4303 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 4304 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 4305 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 4306 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 4307 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 4308 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 4309 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 4310 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 4311 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 4312 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 4313 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 4314 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 4315 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 4316 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 4317 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 4318 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 4319 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 4320 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 4321 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 4322 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 4323 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 4324 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 4325 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 4326 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 4327 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 4328 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 4329 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | _ => False
        else
          if k < 4460 then
            if k < 4430 then
              match k with
              | 4330 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 4332 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 4334 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 4335 => Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 4336 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 4337 => Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 4338 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 4339 => Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 4340 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 4341 => Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 4342 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 4343 => Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 4344 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 4345 => Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 4346 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 4347 => Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 4348 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 4349 => Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 4350 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 4351 => Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 4352 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 4353 => Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 4354 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 4355 => Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 4356 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 4357 => Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 4358 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 4427 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4428 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4429 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | _ => False
            else
              match k with
              | 4430 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 4431 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 4432 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 4433 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 4434 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4435 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 4436 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 4437 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 4438 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 4439 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 4440 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4441 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 4442 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 4443 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 4444 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 4445 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 4446 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 4447 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 4448 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 4449 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 4450 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 4451 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 4452 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 4453 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 4454 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 4455 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 4456 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 4457 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 4458 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 4459 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | _ => False
          else
            if k < 4490 then
              match k with
              | 4460 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 4461 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 4462 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 4463 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 4464 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 4465 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 4466 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 4467 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 4468 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 4469 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 4470 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 4471 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 4472 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 4473 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 4474 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 4475 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 4476 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 4477 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 4478 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 4479 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 4480 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 4481 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 4482 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 4483 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4484 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4485 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 4486 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 4487 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 4488 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 4489 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | _ => False
            else
              match k with
              | 4490 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4491 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 4492 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 4493 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 4494 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 4495 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 4496 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 4497 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148)
              | 4498 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148)
              | 4499 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 4500 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 4501 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 4502 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 4503 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278532)
              | 4504 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278532)
              | 4505 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 4506 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 4615 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4616 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4617 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 4618 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 4619 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 4620 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 4621 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 4622 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4623 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 4624 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 4625 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 4626 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 4627 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | _ => False
  else
    if k < 6797 then
      if k < 5870 then
        if k < 5273 then
          if k < 4787 then
            if k < 4657 then
              match k with
              | 4628 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4629 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 4630 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 4631 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 4632 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 4633 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 4634 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 4635 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 4636 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 4637 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 4638 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 4639 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 4640 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 4641 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 4642 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 4643 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 4644 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 4645 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 4646 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 4647 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 4648 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 4649 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 4650 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 4651 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 4652 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 4653 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 4654 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 4655 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 4656 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | _ => False
            else
              match k with
              | 4657 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 4658 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 4659 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 4660 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 4661 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 4662 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 4663 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 4664 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 4665 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 4666 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 4667 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 4668 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 4669 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 4670 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 4771 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4772 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4773 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 4774 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 4775 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 4776 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 4777 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 4778 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4779 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 4780 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 4781 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 4782 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 4783 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 4784 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4785 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 4786 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | _ => False
          else
            if k < 4817 then
              match k with
              | 4787 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 4788 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 4789 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 4790 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 4791 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 4792 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 4793 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 4794 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 4795 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 4796 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 4797 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 4798 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 4799 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 4800 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 4801 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 4802 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 4803 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 4804 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 4805 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 4806 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 4807 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 4808 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 4809 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 4810 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 4811 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 4812 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 4813 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 4814 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 4815 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 4816 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | _ => False
            else
              match k with
              | 4817 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 4818 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 4819 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 4820 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 4821 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 4822 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 4823 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 4824 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 4825 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 4826 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 4832 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4834 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4836 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 4838 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 5257 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 5258 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 5259 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 5260 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 5261 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 5262 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 5263 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 5264 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 5265 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 5266 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 5267 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 5268 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 5269 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 5270 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 5271 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 5272 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | _ => False
        else
          if k < 5446 then
            if k < 5302 then
              match k with
              | 5273 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 5274 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 5275 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 5276 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 5277 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 5278 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 5279 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 5280 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 5281 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 5282 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 5283 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 5284 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 5285 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 5286 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 5287 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 5288 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 5289 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 5290 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 5291 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 5292 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 5293 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 5294 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 5295 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 5296 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 5297 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 5298 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 5299 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 5300 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 5301 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | _ => False
            else
              match k with
              | 5302 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 5303 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 5304 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 5305 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 5306 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 5307 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 5308 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 5309 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 5310 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 5311 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 5312 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 5408 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 5410 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 5412 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 5414 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 5416 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 5418 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 5420 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 5422 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 5424 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 5426 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 5428 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 5430 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 5432 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 5434 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 5436 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 5438 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 5440 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 5442 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 5444 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | _ => False
          else
            if k < 5840 then
              match k with
              | 5446 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 5448 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 5450 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 5452 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 5454 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 5456 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 5458 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 5460 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 5462 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 5549 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 5551 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 5553 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 5555 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 5557 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 5559 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 5561 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 5563 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 5565 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 5567 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 5569 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 5571 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 5831 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 5832 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 5833 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 5834 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 5835 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 5836 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 5837 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 5838 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 5839 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | _ => False
            else
              match k with
              | 5840 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 5841 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 5842 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 5843 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 5844 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 5845 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 5846 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 5847 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 5848 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 5849 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 5850 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 5851 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 5852 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 5853 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 5854 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 5855 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 5856 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 5857 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 5858 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 5859 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 5860 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 5861 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 5862 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 5863 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 5864 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 5865 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 5866 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 5867 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 5868 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 5869 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | _ => False
      else
        if k < 6677 then
          if k < 6519 then
            if k < 6084 then
              match k with
              | 5870 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 5871 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 5872 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 5873 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 5874 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 5875 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 5876 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 5877 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 5878 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 5879 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 5880 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 5881 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 5882 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 5883 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 5884 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 5885 => Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 5886 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 6060 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 6062 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 6064 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 6066 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 6068 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 6070 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 6072 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 6074 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 6076 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 6078 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 6080 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 6082 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | _ => False
            else
              match k with
              | 6084 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 6086 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 6088 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 6090 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 6092 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 6094 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 6096 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 6098 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 6100 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 6102 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 6104 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 6106 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 6108 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 6110 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 6112 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 6114 => Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 6505 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 6506 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 6507 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 6508 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 6509 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 6510 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 6511 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 6512 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 6513 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 6514 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 6515 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 6516 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 6517 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 6518 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | _ => False
          else
            if k < 6549 then
              match k with
              | 6519 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 6520 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 6521 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 6522 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096)
              | 6523 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 6524 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089)
              | 6525 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 6526 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
              | 6527 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | 6528 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081)
              | 6529 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 6530 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080)
              | 6531 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 6532 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 6533 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 6534 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 6535 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 6536 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 6537 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 6538 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 6539 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 6540 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 6541 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 6542 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 6543 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 6544 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 6545 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 6546 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 6547 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 6548 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | _ => False
            else
              match k with
              | 6549 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 6550 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480)
              | 6551 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 6552 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473)
              | 6553 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 6554 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472)
              | 6555 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 6556 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465)
              | 6557 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 6558 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464)
              | 6559 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 6560 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 6659 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 6660 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 6661 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 6662 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 6663 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 6664 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 6665 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 6666 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 6667 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 6668 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 6669 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 6670 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 6671 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 6672 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 6673 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 6674 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 6675 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 6676 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | _ => False
        else
          if k < 6737 then
            if k < 6707 then
              match k with
              | 6677 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 6678 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 6679 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 6680 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 6681 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 6682 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 6683 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 6684 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 6685 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 6686 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 6687 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 6688 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 6689 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 6690 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 6691 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 6692 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 6693 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 6694 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 6695 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 6696 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 6697 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 6698 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 6699 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 6700 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 6701 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 6702 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 6703 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 6704 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 6705 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 6706 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | _ => False
            else
              match k with
              | 6707 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 6708 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 6709 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 6710 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 6711 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 6712 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 6713 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 6714 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 6715 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 6716 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 6717 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 6718 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 6719 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 6720 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 6721 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 6722 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 6723 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 6724 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 6725 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 6726 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 6727 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 6728 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 6729 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 6730 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 6731 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 6732 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 6733 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 6734 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 6735 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 6736 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | _ => False
          else
            if k < 6767 then
              match k with
              | 6737 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 6738 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 6739 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 6740 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 6741 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 6742 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 6743 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 6744 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 6745 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 6746 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 6747 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 6748 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 6749 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 6750 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 6751 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 6752 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 6753 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 6754 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 6755 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 6756 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 6757 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 6758 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 6759 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 6760 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 6761 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 6762 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 6763 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 6764 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 6765 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 6766 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | _ => False
            else
              match k with
              | 6767 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 6768 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 6769 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 6770 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 6771 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 6772 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 6773 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 6774 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 6775 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 6776 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 6777 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 6778 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 6779 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 6780 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 6781 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 6782 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 6783 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 6784 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 6785 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 6786 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 6787 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 6788 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 6789 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 6790 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 6791 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 6792 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 6793 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 6794 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 6795 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 6796 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | _ => False
    else
      if k < 8387 then
        if k < 7478 then
          if k < 6880 then
            if k < 6850 then
              match k with
              | 6797 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 6798 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 6799 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 6800 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 6801 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 6802 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 6803 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 6804 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 6805 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 6806 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 6807 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 6808 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 6809 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 6810 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 6811 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | 6812 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 6837 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 6838 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 6839 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 6840 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 6841 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 6842 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 6843 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 6844 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 6845 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 6846 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 6847 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 6848 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 6849 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | _ => False
            else
              match k with
              | 6850 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 6851 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 6852 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 6853 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 6854 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 6855 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 6856 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 6857 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 6858 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 6859 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 6860 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 6861 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 6862 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 6863 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 6864 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 6865 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 6866 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 6867 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 6868 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 6869 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 6870 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 6871 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 6872 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | 6873 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 6874 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 6875 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 6876 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 6877 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 6878 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 6879 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | _ => False
          else
            if k < 6910 then
              match k with
              | 6880 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 6881 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 6882 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 6883 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 6884 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 6885 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 6886 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 6887 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 6888 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 6889 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 6890 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 6891 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 6892 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 6893 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 6894 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 6895 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 6896 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 6897 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 6898 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 6899 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 6900 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 6901 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 6902 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | 6903 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 6904 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 6905 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 6906 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 6907 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 6908 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 6909 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | _ => False
            else
              match k with
              | 6910 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 6911 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 6912 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 6913 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 6914 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 6915 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 6916 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 6917 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 6918 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 6919 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 6920 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 6921 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 6922 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 6923 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 6924 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 6925 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 6926 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 6927 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 6928 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 6929 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 6930 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 6931 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 6932 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 6933 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 6934 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 7468 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 7470 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 7472 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 7474 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 7476 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | _ => False
        else
          if k < 8232 then
            if k < 7766 then
              match k with
              | 7478 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 7480 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 7482 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 7484 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 7486 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 7488 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 7490 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 7492 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 7494 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 7496 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 7498 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 7500 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 7502 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 7504 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 7506 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 7508 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 7510 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 7512 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 7514 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 7516 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 7518 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 7520 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 7522 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 7752 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 7754 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 7756 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 7758 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 7760 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 7762 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 7764 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | _ => False
            else
              match k with
              | 7766 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4)
              | 7768 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868)
              | 7770 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964)
              | 7772 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580)
              | 7774 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676)
              | 7776 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292)
              | 7778 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388)
              | 7780 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 7782 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 7784 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 7786 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 7788 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 7790 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 7792 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 7794 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12)
              | 7796 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876)
              | 7798 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972)
              | 7800 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588)
              | 7802 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684)
              | 7804 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300)
              | 7806 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396)
              | 8223 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 8224 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 8225 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 8226 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 8227 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 8228 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 8229 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 8230 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 8231 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | _ => False
          else
            if k < 8262 then
              match k with
              | 8232 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 8233 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 8234 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 8235 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 8236 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 8237 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 8238 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 8239 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 8240 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096)
              | 8241 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 8242 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089)
              | 8243 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 8244 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
              | 8245 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | 8246 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081)
              | 8247 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 8248 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080)
              | 8249 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 8250 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 8251 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 8252 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 8253 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 8254 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 8255 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 8256 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 8257 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 8258 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 8259 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 8260 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 8261 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | _ => False
            else
              match k with
              | 8262 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 8263 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 8264 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 8265 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 8266 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 8267 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 8268 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480)
              | 8269 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 8270 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473)
              | 8271 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 8272 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472)
              | 8273 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 8274 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465)
              | 8275 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 8276 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464)
              | 8277 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 8278 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 8361 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 8363 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 8365 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 8367 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 8369 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 8371 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 8373 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 8375 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 8377 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 8379 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 8381 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 8383 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 8385 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | _ => False
      else
        if k < 9415 then
          if k < 9051 then
            if k < 8526 then
              match k with
              | 8387 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 8389 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 8391 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 8393 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 8395 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 8397 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 8399 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 8401 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 8505 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 8506 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 8507 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 8508 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 8509 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 8510 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 8511 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 8512 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 8513 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 8514 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 8515 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 8516 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 8517 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 8518 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 8519 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 8520 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 8521 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 8522 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 8523 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 8524 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 8525 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | _ => False
            else
              match k with
              | 8526 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 8527 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 8528 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 8529 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 8530 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 8531 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 8532 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 9005 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9007 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 9009 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 9011 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 9013 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 9015 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 9017 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 9019 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 9021 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 9023 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 9025 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 9027 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 9029 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 9031 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 9033 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 9035 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 9037 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096)
              | 9039 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480)
              | 9041 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089)
              | 9043 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473)
              | 9045 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
              | 9047 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472)
              | 9049 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081)
              | _ => False
          else
            if k < 9169 then
              match k with
              | 9051 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465)
              | 9053 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080)
              | 9055 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464)
              | 9057 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 9059 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 9119 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9121 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 9123 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 9125 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 9127 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 9129 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 9131 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 9133 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 9135 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 9137 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 9139 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 9141 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 9143 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 9145 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 9147 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 9149 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 9151 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 9153 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 9155 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 9157 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 9159 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 9161 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 9163 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 9165 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 9167 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | _ => False
            else
              match k with
              | 9169 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 9171 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 9173 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 9175 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 9177 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 9179 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 9181 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 9183 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 9185 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 9187 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 9189 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 9191 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 9193 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 9195 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 9197 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 9199 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 9201 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 9203 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 9205 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 9207 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 9209 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 9211 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 9213 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 9215 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 9409 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9410 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 9411 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 9412 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 9413 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 9414 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | _ => False
        else
          if k < 9475 then
            if k < 9445 then
              match k with
              | 9415 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 9416 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 9417 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 9418 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 9419 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 9420 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 9421 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 9422 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 9423 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24)
              | 9424 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24)
              | 9425 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888)
              | 9426 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888)
              | 9427 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984)
              | 9428 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984)
              | 9429 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600)
              | 9430 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600)
              | 9431 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696)
              | 9432 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696)
              | 9433 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312)
              | 9434 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312)
              | 9435 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408)
              | 9436 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408)
              | 9437 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17)
              | 9438 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17)
              | 9439 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881)
              | 9440 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881)
              | 9441 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977)
              | 9442 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977)
              | 9443 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593)
              | 9444 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593)
              | _ => False
            else
              match k with
              | 9445 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689)
              | 9446 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689)
              | 9447 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305)
              | 9448 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305)
              | 9449 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401)
              | 9450 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401)
              | 9451 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 9452 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 9453 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 9454 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 9455 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 9456 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 9457 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 9458 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 9459 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 9460 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 9461 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 9462 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 9463 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 9464 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 9465 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9)
              | 9466 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9)
              | 9467 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873)
              | 9468 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873)
              | 9469 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969)
              | 9470 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969)
              | 9471 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585)
              | 9472 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585)
              | 9473 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681)
              | 9474 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681)
              | _ => False
          else
            if k < 9505 then
              match k with
              | 9475 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297)
              | 9476 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297)
              | 9477 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393)
              | 9478 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393)
              | 9479 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 9480 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8)
              | 9481 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 9482 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872)
              | 9483 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 9484 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968)
              | 9485 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 9486 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584)
              | 9487 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 9488 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680)
              | 9489 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 9490 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296)
              | 9491 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 9492 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392)
              | 9493 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 9494 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 9495 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 9496 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 9497 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 9498 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 9499 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 9500 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 9501 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 9502 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 9503 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 9504 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | _ => False
            else
              match k with
              | 9505 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 9506 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 10315 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 10317 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4)
              | 10319 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8)
              | 10321 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12)
              | 10323 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 10325 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868)
              | 10327 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872)
              | 10329 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876)
              | 10331 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 10333 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964)
              | 10335 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968)
              | 10337 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972)
              | 10339 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 10341 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580)
              | 10343 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584)
              | 10345 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588)
              | 10347 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 10349 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676)
              | 10351 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680)
              | 10353 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684)
              | 10355 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 10357 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292)
              | 10359 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296)
              | 10361 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300)
              | 10363 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 10365 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388)
              | 10367 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392)
              | 10369 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396)
              | _ => False

def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach114658.val t A B (rest t A B)

theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 50) (hid : (if rev then 50 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 50 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach114658.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 50) (hid : (if rev then 50 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 50 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach114658.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 50) (hid : (if rev then 50 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 50 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach114658.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 50)
    (hid : (if rev then 50 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 50 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach114658.val Selector.valuation
  rw [show (if rev then 50 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 50)
    (hid : (if rev then 50 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (50 + k + 1) := by
  unfold v Attach114658.val Selector.valuation
  have hlen : 50 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

theorem aux469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 469 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 469 (by decide)]
  rfl

theorem aux470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 470 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 470 (by decide)]
  rfl

theorem aux471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 471 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 471 (by decide)]
  rfl

theorem aux472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 472 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 472 (by decide)]
  rfl

theorem aux493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 493 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 493 (by decide)]
  rfl

theorem aux495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 495 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 495 (by decide)]
  rfl

theorem aux497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 497 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 497 (by decide)]
  rfl

theorem aux499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 499 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 499 (by decide)]
  rfl

theorem aux501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 501 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 501 (by decide)]
  rfl

theorem aux503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 503 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 503 (by decide)]
  rfl

theorem aux509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 509 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 509 (by decide)]
  rfl

theorem aux511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 511 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 511 (by decide)]
  rfl

theorem aux513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 513 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 513 (by decide)]
  rfl

theorem aux515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 515 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 515 (by decide)]
  rfl

theorem aux517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 517 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 517 (by decide)]
  rfl

theorem aux519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 519 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 519 (by decide)]
  rfl

theorem aux525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 525 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 525 (by decide)]
  rfl

theorem aux527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 527 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 527 (by decide)]
  rfl

theorem aux529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 529 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 529 (by decide)]
  rfl

theorem aux531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 531 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 531 (by decide)]
  rfl

theorem aux533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 533 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 533 (by decide)]
  rfl

theorem aux541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 541 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 541 (by decide)]
  rfl

theorem aux543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 543 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 543 (by decide)]
  rfl

theorem aux545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 545 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 545 (by decide)]
  rfl

theorem aux547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 547 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 547 (by decide)]
  rfl

theorem aux549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 549 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 549 (by decide)]
  rfl

theorem aux551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 551 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 551 (by decide)]
  rfl

theorem aux565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 565 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 565 (by decide)]
  rfl

theorem aux573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 573 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 573 (by decide)]
  rfl

theorem aux575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 575 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 575 (by decide)]
  rfl

theorem aux577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 577 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 577 (by decide)]
  rfl

theorem aux579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 579 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 579 (by decide)]
  rfl

theorem aux581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 581 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 581 (by decide)]
  rfl

theorem aux595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 595 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 595 (by decide)]
  rfl

theorem aux596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 596 (by decide)]
  rfl

theorem aux597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 597 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 597 (by decide)]
  rfl

theorem aux598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 598 (by decide)]
  rfl

theorem aux599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 599 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 599 (by decide)]
  rfl

theorem aux600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 600 (by decide)]
  rfl

theorem aux602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 602 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 602 (by decide)]
  rfl

theorem aux604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 604 (by decide)]
  rfl

theorem aux605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 605 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 605 (by decide)]
  rfl

theorem aux606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 606 (by decide)]
  rfl

theorem aux607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 607 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 607 (by decide)]
  rfl

theorem aux608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 608 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 608 (by decide)]
  rfl

theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

theorem aux610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 610 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 610 (by decide)]
  rfl

theorem aux611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 611 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 611 (by decide)]
  rfl

theorem aux612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 612 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 612 (by decide)]
  rfl

theorem aux613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 613 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 613 (by decide)]
  rfl

theorem aux614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 614 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 614 (by decide)]
  rfl

theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

theorem aux616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 616 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 616 (by decide)]
  rfl

theorem aux617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 617 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 617 (by decide)]
  rfl

theorem aux618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 618 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 618 (by decide)]
  rfl

theorem aux619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 619 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 619 (by decide)]
  rfl

theorem aux620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 620 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 620 (by decide)]
  rfl

theorem aux621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 621 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 621 (by decide)]
  rfl

theorem aux622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 622 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 622 (by decide)]
  rfl

theorem aux623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 623 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 623 (by decide)]
  rfl

theorem aux624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 624 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 624 (by decide)]
  rfl

theorem aux625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 625 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 625 (by decide)]
  rfl

theorem aux626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 626 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 626 (by decide)]
  rfl

theorem aux627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 627 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 627 (by decide)]
  rfl

theorem aux628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 628 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 628 (by decide)]
  rfl

theorem aux629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 629 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 629 (by decide)]
  rfl

theorem aux630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 630 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 630 (by decide)]
  rfl

theorem aux631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 631 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 631 (by decide)]
  rfl

theorem aux632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 632 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 632 (by decide)]
  rfl

theorem aux634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 634 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 634 (by decide)]
  rfl

theorem aux636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 636 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 636 (by decide)]
  rfl

theorem aux637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 637 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 637 (by decide)]
  rfl

theorem aux638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 638 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 638 (by decide)]
  rfl

theorem aux639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 639 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 639 (by decide)]
  rfl

theorem aux640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 640 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 640 (by decide)]
  rfl

theorem aux641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 641 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 641 (by decide)]
  rfl

theorem aux642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 642 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 642 (by decide)]
  rfl

theorem aux643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 643 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 643 (by decide)]
  rfl

theorem aux644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 644 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 644 (by decide)]
  rfl

theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

theorem aux646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 646 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 646 (by decide)]
  rfl

theorem aux647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 647 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 647 (by decide)]
  rfl

theorem aux648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 648 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 648 (by decide)]
  rfl

theorem aux649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 649 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 649 (by decide)]
  rfl

theorem aux650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 650 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 650 (by decide)]
  rfl

theorem aux651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 651 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 651 (by decide)]
  rfl

theorem aux652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 652 (by decide)]
  rfl

theorem aux653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 653 (by decide)]
  rfl

theorem aux654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 654 (by decide)]
  rfl

theorem aux655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 655 (by decide)]
  rfl

theorem aux656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 656 (by decide)]
  rfl

theorem aux658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 658 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 658 (by decide)]
  rfl

theorem aux660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 660 (by decide)]
  rfl

theorem aux661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 661 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 661 (by decide)]
  rfl

theorem aux662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 662 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 662 (by decide)]
  rfl

theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

theorem aux664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 664 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 664 (by decide)]
  rfl

theorem aux665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 665 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 665 (by decide)]
  rfl

theorem aux666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 666 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 666 (by decide)]
  rfl

theorem aux667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 667 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 667 (by decide)]
  rfl

theorem aux668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 668 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 668 (by decide)]
  rfl

theorem aux670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 670 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 670 (by decide)]
  rfl

theorem aux672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 672 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 672 (by decide)]
  rfl

theorem aux673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 673 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 673 (by decide)]
  rfl

theorem aux674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 674 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 674 (by decide)]
  rfl

theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

theorem aux676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 676 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_0 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 676 (by decide)]
  rfl

theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

theorem aux793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 793 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 793 (by decide)]
  rfl

theorem aux795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 795 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 795 (by decide)]
  rfl

theorem aux797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 797 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 797 (by decide)]
  rfl

theorem aux799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 799 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 799 (by decide)]
  rfl

theorem aux801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 801 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 801 (by decide)]
  rfl

theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

theorem aux865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 865 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 865 (by decide)]
  rfl

theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

theorem aux1015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1015 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1015 (by decide)]
  rfl

theorem aux1016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1016 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1016 (by decide)]
  rfl

theorem aux1017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1017 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1017 (by decide)]
  rfl

theorem aux1018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1018 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1018 (by decide)]
  rfl

theorem aux1019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1019 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1019 (by decide)]
  rfl

theorem aux1020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1020 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1020 (by decide)]
  rfl

theorem aux1021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1021 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1021 (by decide)]
  rfl

theorem aux1022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1022 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1022 (by decide)]
  rfl

theorem aux1023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1023 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1023 (by decide)]
  rfl

theorem aux1024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1024 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1024 (by decide)]
  rfl

theorem aux1025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1025 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1025 (by decide)]
  rfl

theorem aux1026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1026 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1026 (by decide)]
  rfl

theorem aux1027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1027 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1027 (by decide)]
  rfl

theorem aux1028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1028 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1028 (by decide)]
  rfl

theorem aux1029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1029 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1029 (by decide)]
  rfl

theorem aux1030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1030 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1030 (by decide)]
  rfl

theorem aux1031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1031 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1031 (by decide)]
  rfl

theorem aux1032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1032 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1032 (by decide)]
  rfl

theorem aux1033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1033 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1033 (by decide)]
  rfl

theorem aux1034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1034 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1034 (by decide)]
  rfl

theorem aux1035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1035 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1035 (by decide)]
  rfl

theorem aux1036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1036 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1036 (by decide)]
  rfl

theorem aux1037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1037 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1037 (by decide)]
  rfl

theorem aux1038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1038 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1038 (by decide)]
  rfl

theorem aux1039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1039 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1039 (by decide)]
  rfl

theorem aux1040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1040 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1040 (by decide)]
  rfl

theorem aux1041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1041 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1041 (by decide)]
  rfl

theorem aux1042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1042 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1042 (by decide)]
  rfl

theorem aux1043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1043 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1043 (by decide)]
  rfl

theorem aux1044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1044 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1044 (by decide)]
  rfl

theorem aux1045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1045 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1045 (by decide)]
  rfl

theorem aux1046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1046 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1046 (by decide)]
  rfl

theorem aux1047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1047 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1047 (by decide)]
  rfl

theorem aux1048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1048 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1048 (by decide)]
  rfl

theorem aux1049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1049 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1049 (by decide)]
  rfl

theorem aux1050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1050 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1050 (by decide)]
  rfl

theorem aux1051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1051 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1051 (by decide)]
  rfl

theorem aux1052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1052 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1052 (by decide)]
  rfl

theorem aux1053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1053 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1053 (by decide)]
  rfl

theorem aux1054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1054 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1054 (by decide)]
  rfl

theorem aux1055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1055 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1055 (by decide)]
  rfl

theorem aux1056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1056 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1056 (by decide)]
  rfl

theorem aux1057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1057 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1057 (by decide)]
  rfl

theorem aux1058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1058 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1058 (by decide)]
  rfl

theorem aux1059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1059 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1059 (by decide)]
  rfl

theorem aux1060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1060 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1060 (by decide)]
  rfl

theorem aux1061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1061 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1061 (by decide)]
  rfl

theorem aux1062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1062 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1062 (by decide)]
  rfl

theorem aux1063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1063 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1063 (by decide)]
  rfl

theorem aux1064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1064 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1064 (by decide)]
  rfl

theorem aux1065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1065 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1065 (by decide)]
  rfl

theorem aux1066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1066 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1066 (by decide)]
  rfl

theorem aux1067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1067 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1067 (by decide)]
  rfl

theorem aux1068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1068 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1068 (by decide)]
  rfl

theorem aux1069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1069 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1069 (by decide)]
  rfl

theorem aux1070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1070 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1070 (by decide)]
  rfl

theorem aux1071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1071 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1071 (by decide)]
  rfl

theorem aux1072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1072 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1072 (by decide)]
  rfl

theorem aux1073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1073 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1073 (by decide)]
  rfl

theorem aux1074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1074 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1074 (by decide)]
  rfl

theorem aux1075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1075 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1075 (by decide)]
  rfl

theorem aux1076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1076 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1076 (by decide)]
  rfl

theorem aux1077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1077 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1077 (by decide)]
  rfl

theorem aux1078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1078 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1078 (by decide)]
  rfl

theorem aux1079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1079 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1079 (by decide)]
  rfl

theorem aux1080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1080 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1080 (by decide)]
  rfl

theorem aux1081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1081 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1081 (by decide)]
  rfl

theorem aux1082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1082 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1082 (by decide)]
  rfl

theorem aux1083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1083 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1083 (by decide)]
  rfl

theorem aux1084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1084 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1084 (by decide)]
  rfl

theorem aux1085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1085 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1085 (by decide)]
  rfl

theorem aux1086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1086 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1086 (by decide)]
  rfl

theorem aux1087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1087 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1087 (by decide)]
  rfl

theorem aux1088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1088 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1088 (by decide)]
  rfl

theorem aux1089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1089 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1089 (by decide)]
  rfl

theorem aux1090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1090 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1090 (by decide)]
  rfl

theorem aux1091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1091 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1091 (by decide)]
  rfl

theorem aux1092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1092 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1092 (by decide)]
  rfl

theorem aux1093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1093 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1093 (by decide)]
  rfl

theorem aux1094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1094 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1094 (by decide)]
  rfl

theorem aux1095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1095 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1095 (by decide)]
  rfl

theorem aux1096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1096 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1096 (by decide)]
  rfl

theorem aux1097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1097 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1097 (by decide)]
  rfl

theorem aux1098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1098 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1098 (by decide)]
  rfl

theorem aux1099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1099 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1099 (by decide)]
  rfl

theorem aux1100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1100 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1100 (by decide)]
  rfl

theorem aux1101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1101 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1101 (by decide)]
  rfl

theorem aux1102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1102 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1102 (by decide)]
  rfl

theorem aux1103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1103 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1103 (by decide)]
  rfl

theorem aux1104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1104 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1104 (by decide)]
  rfl

theorem aux1105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1105 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1105 (by decide)]
  rfl

theorem aux1106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1106 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1106 (by decide)]
  rfl

theorem aux1107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1107 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1107 (by decide)]
  rfl

theorem aux1108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1108 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1108 (by decide)]
  rfl

theorem aux1109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1109 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1109 (by decide)]
  rfl

theorem aux1110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1110 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1110 (by decide)]
  rfl

theorem aux1111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1111 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1111 (by decide)]
  rfl

theorem aux1112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1112 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1112 (by decide)]
  rfl

theorem aux1134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1134 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1134 (by decide)]
  rfl

theorem aux1136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1136 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1136 (by decide)]
  rfl

theorem aux1138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1138 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1138 (by decide)]
  rfl

theorem aux1140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1140 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1140 (by decide)]
  rfl

theorem aux1142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1142 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1142 (by decide)]
  rfl

theorem aux1144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1144 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1144 (by decide)]
  rfl

theorem aux1146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1146 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1146 (by decide)]
  rfl

theorem aux1148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1148 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1148 (by decide)]
  rfl

theorem aux1150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1150 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1150 (by decide)]
  rfl

theorem aux1152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1152 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1152 (by decide)]
  rfl

theorem aux1154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1154 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1154 (by decide)]
  rfl

theorem aux1156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1156 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1156 (by decide)]
  rfl

theorem aux1158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1158 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1158 (by decide)]
  rfl

theorem aux1160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1160 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1160 (by decide)]
  rfl

theorem aux1162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1162 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1162 (by decide)]
  rfl

theorem aux1164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1164 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1164 (by decide)]
  rfl

theorem aux1166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1166 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1166 (by decide)]
  rfl

theorem aux1168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1168 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1168 (by decide)]
  rfl

theorem aux1170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1170 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1170 (by decide)]
  rfl

theorem aux1172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1172 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1172 (by decide)]
  rfl

theorem aux1174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1174 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1174 (by decide)]
  rfl

theorem aux1176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1176 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1176 (by decide)]
  rfl

theorem aux1178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1178 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1178 (by decide)]
  rfl

theorem aux1180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1180 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1180 (by decide)]
  rfl

theorem aux1182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1182 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1182 (by decide)]
  rfl

theorem aux1184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1184 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1184 (by decide)]
  rfl

theorem aux1186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1186 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1186 (by decide)]
  rfl

theorem aux1188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1188 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1188 (by decide)]
  rfl

theorem aux1319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1319 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1319 (by decide)]
  rfl

theorem aux1320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1320 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1320 (by decide)]
  rfl

theorem aux1321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1321 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1321 (by decide)]
  rfl

theorem aux1322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1322 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1322 (by decide)]
  rfl

theorem aux1323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1323 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1323 (by decide)]
  rfl

theorem aux1324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1324 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1324 (by decide)]
  rfl

theorem aux1325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1325 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1325 (by decide)]
  rfl

theorem aux1326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1326 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1326 (by decide)]
  rfl

theorem aux1327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1327 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1327 (by decide)]
  rfl

theorem aux1328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1328 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1328 (by decide)]
  rfl

theorem aux1329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1329 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1329 (by decide)]
  rfl

theorem aux1330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1330 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1330 (by decide)]
  rfl

theorem aux1331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1331 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1331 (by decide)]
  rfl

theorem aux1332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1332 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1332 (by decide)]
  rfl

theorem aux1333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1333 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1333 (by decide)]
  rfl

theorem aux1334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1334 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1334 (by decide)]
  rfl

theorem aux1335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1335 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1335 (by decide)]
  rfl

theorem aux1336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1336 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1336 (by decide)]
  rfl

theorem aux1337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1337 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1337 (by decide)]
  rfl

theorem aux1338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1338 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1338 (by decide)]
  rfl

theorem aux1339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1339 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1339 (by decide)]
  rfl

theorem aux1340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1340 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1340 (by decide)]
  rfl

theorem aux1341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1341 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1341 (by decide)]
  rfl

theorem aux1342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1342 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1342 (by decide)]
  rfl

theorem aux1343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1343 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1343 (by decide)]
  rfl

theorem aux1344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1344 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1344 (by decide)]
  rfl

theorem aux1345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1345 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1345 (by decide)]
  rfl

theorem aux1346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1346 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1346 (by decide)]
  rfl

theorem aux1347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1347 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1347 (by decide)]
  rfl

theorem aux1348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1348 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1348 (by decide)]
  rfl

theorem aux1349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1349 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1349 (by decide)]
  rfl

theorem aux1350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1350 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1350 (by decide)]
  rfl

theorem aux1351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1351 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1351 (by decide)]
  rfl

theorem aux1352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1352 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1352 (by decide)]
  rfl

theorem aux1353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1353 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1353 (by decide)]
  rfl

theorem aux1354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1354 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1354 (by decide)]
  rfl

theorem aux1355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1355 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1355 (by decide)]
  rfl

theorem aux1356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1356 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1356 (by decide)]
  rfl

theorem aux1357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1357 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1357 (by decide)]
  rfl

theorem aux1358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1358 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1358 (by decide)]
  rfl

theorem aux1359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1359 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1359 (by decide)]
  rfl

theorem aux1360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1360 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1360 (by decide)]
  rfl

theorem aux1361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1361 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1361 (by decide)]
  rfl

theorem aux1362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1362 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1362 (by decide)]
  rfl

theorem aux1363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1363 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1363 (by decide)]
  rfl

theorem aux1364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1364 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1364 (by decide)]
  rfl

theorem aux1365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1365 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1365 (by decide)]
  rfl

theorem aux1366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1366 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1366 (by decide)]
  rfl

theorem aux1367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1367 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1367 (by decide)]
  rfl

theorem aux1368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1368 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1368 (by decide)]
  rfl

theorem aux1369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1369 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1369 (by decide)]
  rfl

theorem aux1370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1370 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1370 (by decide)]
  rfl

theorem aux1371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1371 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1371 (by decide)]
  rfl

theorem aux1372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1372 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1372 (by decide)]
  rfl

theorem aux1373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1373 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1373 (by decide)]
  rfl

theorem aux1374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1374 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1374 (by decide)]
  rfl

theorem aux1595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1595 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1595 (by decide)]
  rfl

theorem aux1596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1596 (by decide)]
  rfl

theorem aux1597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1597 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1597 (by decide)]
  rfl

theorem aux1598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1598 (by decide)]
  rfl

theorem aux1599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1599 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1599 (by decide)]
  rfl

theorem aux1600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1600 (by decide)]
  rfl

theorem aux1601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1601 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1601 (by decide)]
  rfl

theorem aux1602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1602 (by decide)]
  rfl

theorem aux1603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1603 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1603 (by decide)]
  rfl

theorem aux1604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1604 (by decide)]
  rfl

theorem aux1605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1605 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1605 (by decide)]
  rfl

theorem aux1606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1606 (by decide)]
  rfl

theorem aux1607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1607 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1607 (by decide)]
  rfl

theorem aux1608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1608 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1608 (by decide)]
  rfl

theorem aux1609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1609 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1609 (by decide)]
  rfl

theorem aux1610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1610 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1610 (by decide)]
  rfl

theorem aux1611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1611 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1611 (by decide)]
  rfl

theorem aux1612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1612 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1612 (by decide)]
  rfl

theorem aux1613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1613 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1613 (by decide)]
  rfl

theorem aux1614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1614 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1614 (by decide)]
  rfl

theorem aux1615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1615 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1615 (by decide)]
  rfl

theorem aux1616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1616 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1616 (by decide)]
  rfl

theorem aux1617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1617 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1617 (by decide)]
  rfl

theorem aux1618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1618 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1618 (by decide)]
  rfl

theorem aux1619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1619 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1619 (by decide)]
  rfl

theorem aux1620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1620 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1620 (by decide)]
  rfl

theorem aux1621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1621 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1621 (by decide)]
  rfl

theorem aux1622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1622 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1622 (by decide)]
  rfl

theorem aux1703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1703 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1703 (by decide)]
  rfl

theorem aux1704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1704 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1704 (by decide)]
  rfl

theorem aux1705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1705 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1705 (by decide)]
  rfl

theorem aux1706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1706 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1706 (by decide)]
  rfl

theorem aux1707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1707 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1707 (by decide)]
  rfl

theorem aux1708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1708 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1708 (by decide)]
  rfl

theorem aux1709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1709 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1709 (by decide)]
  rfl

theorem aux1710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1710 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1710 (by decide)]
  rfl

theorem aux1711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1711 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1711 (by decide)]
  rfl

theorem aux1712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1712 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1712 (by decide)]
  rfl

theorem aux1713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1713 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1713 (by decide)]
  rfl

theorem aux1714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1714 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1714 (by decide)]
  rfl

theorem aux1715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1715 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1715 (by decide)]
  rfl

theorem aux1716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1716 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1716 (by decide)]
  rfl

theorem aux1717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1717 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1717 (by decide)]
  rfl

theorem aux1718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1718 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1718 (by decide)]
  rfl

theorem aux1719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1719 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1719 (by decide)]
  rfl

theorem aux1720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1720 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1720 (by decide)]
  rfl

theorem aux1721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1721 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1721 (by decide)]
  rfl

theorem aux1722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1722 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1722 (by decide)]
  rfl

theorem aux1723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1723 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1723 (by decide)]
  rfl

theorem aux1724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1724 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1724 (by decide)]
  rfl

theorem aux1725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1725 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1725 (by decide)]
  rfl

theorem aux1726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1726 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1726 (by decide)]
  rfl

theorem aux1727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1727 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1727 (by decide)]
  rfl

theorem aux1728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1728 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1728 (by decide)]
  rfl

theorem aux1729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1729 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1729 (by decide)]
  rfl

theorem aux1730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1730 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1730 (by decide)]
  rfl

theorem aux1731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1731 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1731 (by decide)]
  rfl

theorem aux1732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1732 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1732 (by decide)]
  rfl

theorem aux1733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1733 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1733 (by decide)]
  rfl

theorem aux1734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1734 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1734 (by decide)]
  rfl

theorem aux1735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1735 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1735 (by decide)]
  rfl

theorem aux1736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1736 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1736 (by decide)]
  rfl

theorem aux1737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1737 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1737 (by decide)]
  rfl

theorem aux1738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1738 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1738 (by decide)]
  rfl

theorem aux1739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1739 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1739 (by decide)]
  rfl

theorem aux1740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1740 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1740 (by decide)]
  rfl

theorem aux1741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1741 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1741 (by decide)]
  rfl

theorem aux1742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1742 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1742 (by decide)]
  rfl

theorem aux1743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1743 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1743 (by decide)]
  rfl

theorem aux1744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1744 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1744 (by decide)]
  rfl

theorem aux1745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1745 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1745 (by decide)]
  rfl

theorem aux1746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1746 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1746 (by decide)]
  rfl

theorem aux1747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1747 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1747 (by decide)]
  rfl

theorem aux1748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1748 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1748 (by decide)]
  rfl

theorem aux1749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1749 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1749 (by decide)]
  rfl

theorem aux1750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1750 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1750 (by decide)]
  rfl

theorem aux1751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1751 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1751 (by decide)]
  rfl

theorem aux1752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1752 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1752 (by decide)]
  rfl

theorem aux1753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1753 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1753 (by decide)]
  rfl

theorem aux1754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1754 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1754 (by decide)]
  rfl

theorem aux1755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1755 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1755 (by decide)]
  rfl

theorem aux1756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1756 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1756 (by decide)]
  rfl

theorem aux1757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1757 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1757 (by decide)]
  rfl

theorem aux1758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1758 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1758 (by decide)]
  rfl

theorem aux1759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1759 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1759 (by decide)]
  rfl

theorem aux1760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1760 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1760 (by decide)]
  rfl

theorem aux1761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1761 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1761 (by decide)]
  rfl

theorem aux1762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1762 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1762 (by decide)]
  rfl

theorem aux1763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1763 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1763 (by decide)]
  rfl

theorem aux1764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1764 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1764 (by decide)]
  rfl

theorem aux1765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1765 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1765 (by decide)]
  rfl

theorem aux1766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1766 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1766 (by decide)]
  rfl

theorem aux1767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1767 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1767 (by decide)]
  rfl

theorem aux1768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1768 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1768 (by decide)]
  rfl

theorem aux1769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1769 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1769 (by decide)]
  rfl

theorem aux1770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1770 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1770 (by decide)]
  rfl

theorem aux1771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1771 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1771 (by decide)]
  rfl

theorem aux1772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1772 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1772 (by decide)]
  rfl

theorem aux1773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1773 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1773 (by decide)]
  rfl

theorem aux1774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1774 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1774 (by decide)]
  rfl

theorem aux1775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1775 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1775 (by decide)]
  rfl

theorem aux1776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1776 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1776 (by decide)]
  rfl

theorem aux1777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1777 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1777 (by decide)]
  rfl

theorem aux1778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1778 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1778 (by decide)]
  rfl

theorem aux1779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1779 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1779 (by decide)]
  rfl

theorem aux1780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1780 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1780 (by decide)]
  rfl

theorem aux1781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1781 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1781 (by decide)]
  rfl

theorem aux1782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1782 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1782 (by decide)]
  rfl

theorem aux1783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1783 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1783 (by decide)]
  rfl

theorem aux1784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1784 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1784 (by decide)]
  rfl

theorem aux1785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1785 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1785 (by decide)]
  rfl

theorem aux1786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1786 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1786 (by decide)]
  rfl

theorem aux1787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1787 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1787 (by decide)]
  rfl

theorem aux1788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1788 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1788 (by decide)]
  rfl

theorem aux1789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1789 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1789 (by decide)]
  rfl

theorem aux1790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1790 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1790 (by decide)]
  rfl

theorem aux1791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1791 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1791 (by decide)]
  rfl

theorem aux1792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1792 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1792 (by decide)]
  rfl

theorem aux1793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1793 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1793 (by decide)]
  rfl

theorem aux1794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1794 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1794 (by decide)]
  rfl

theorem aux1795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1795 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1795 (by decide)]
  rfl

theorem aux1796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1796 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1796 (by decide)]
  rfl

theorem aux1797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1797 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1797 (by decide)]
  rfl

theorem aux1798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1798 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1798 (by decide)]
  rfl

theorem aux1799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1799 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1799 (by decide)]
  rfl

theorem aux1800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1800 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1800 (by decide)]
  rfl

theorem aux1849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1849 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1849 (by decide)]
  rfl

theorem aux1850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1850 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1850 (by decide)]
  rfl

theorem aux1851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1851 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1851 (by decide)]
  rfl

theorem aux1852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1852 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1852 (by decide)]
  rfl

theorem aux1853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1853 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1853 (by decide)]
  rfl

theorem aux1854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1854 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1854 (by decide)]
  rfl

theorem aux1855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1855 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1855 (by decide)]
  rfl

theorem aux1856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1856 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1856 (by decide)]
  rfl

theorem aux1857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1857 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1857 (by decide)]
  rfl

theorem aux1858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1858 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1858 (by decide)]
  rfl

theorem aux1859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1859 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1859 (by decide)]
  rfl

theorem aux1860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1860 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1860 (by decide)]
  rfl

theorem aux1861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1861 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1861 (by decide)]
  rfl

theorem aux1862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1862 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1862 (by decide)]
  rfl

theorem aux1863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1863 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1863 (by decide)]
  rfl

theorem aux1864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1864 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1864 (by decide)]
  rfl

theorem aux1865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1865 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1865 (by decide)]
  rfl

theorem aux1866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1866 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1866 (by decide)]
  rfl

theorem aux1867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1867 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1867 (by decide)]
  rfl

theorem aux1868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1868 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1868 (by decide)]
  rfl

theorem aux1869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1869 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1869 (by decide)]
  rfl

theorem aux1870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1870 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1870 (by decide)]
  rfl

theorem aux1871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1871 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1871 (by decide)]
  rfl

theorem aux1872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1872 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1872 (by decide)]
  rfl

theorem aux1873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1873 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1873 (by decide)]
  rfl

theorem aux1874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1874 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1874 (by decide)]
  rfl

theorem aux1875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1875 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1875 (by decide)]
  rfl

theorem aux1876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1876 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 1876 (by decide)]
  rfl

theorem aux2229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2229 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2229 (by decide)]
  rfl

theorem aux2231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2231 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2231 (by decide)]
  rfl

theorem aux2233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2233 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2233 (by decide)]
  rfl

theorem aux2235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2235 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2235 (by decide)]
  rfl

theorem aux2237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2237 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2237 (by decide)]
  rfl

theorem aux2239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2239 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2239 (by decide)]
  rfl

theorem aux2241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2241 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2241 (by decide)]
  rfl

theorem aux2243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2243 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2243 (by decide)]
  rfl

theorem aux2245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2245 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2245 (by decide)]
  rfl

theorem aux2247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2247 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2247 (by decide)]
  rfl

theorem aux2249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2249 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2249 (by decide)]
  rfl

theorem aux2251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2251 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2251 (by decide)]
  rfl

theorem aux2253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2253 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2253 (by decide)]
  rfl

theorem aux2255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2255 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2255 (by decide)]
  rfl

theorem aux2257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2257 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2257 (by decide)]
  rfl

theorem aux2259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2259 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2259 (by decide)]
  rfl

theorem aux2261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2261 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2261 (by decide)]
  rfl

theorem aux2263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2263 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2263 (by decide)]
  rfl

theorem aux2265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2265 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2265 (by decide)]
  rfl

theorem aux2267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2267 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2267 (by decide)]
  rfl

theorem aux2269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2269 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2269 (by decide)]
  rfl

theorem aux2271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2271 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2271 (by decide)]
  rfl

theorem aux2273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2273 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2273 (by decide)]
  rfl

theorem aux2275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2275 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2275 (by decide)]
  rfl

theorem aux2277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2277 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2277 (by decide)]
  rfl

theorem aux2279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2279 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2279 (by decide)]
  rfl

theorem aux2281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2281 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2281 (by decide)]
  rfl

theorem aux2283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2283 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_5 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2283 (by decide)]
  rfl

theorem aux2413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2413 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278532) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2413 (by decide)]
  rfl

theorem aux2415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2415 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278532) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2415 (by decide)]
  rfl

theorem aux2533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2533 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2533 (by decide)]
  rfl

theorem aux2534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2534 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2534 (by decide)]
  rfl

theorem aux2535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2535 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2535 (by decide)]
  rfl

theorem aux2536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2536 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2536 (by decide)]
  rfl

theorem aux2537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2537 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2537 (by decide)]
  rfl

theorem aux2538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2538 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2538 (by decide)]
  rfl

theorem aux2539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2539 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2539 (by decide)]
  rfl

theorem aux2540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2540 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2540 (by decide)]
  rfl

theorem aux2541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2541 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2541 (by decide)]
  rfl

theorem aux2542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2542 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2542 (by decide)]
  rfl

theorem aux2543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2543 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2543 (by decide)]
  rfl

theorem aux2544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2544 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2544 (by decide)]
  rfl

theorem aux2545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2545 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2545 (by decide)]
  rfl

theorem aux2546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2546 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2546 (by decide)]
  rfl

theorem aux2547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2547 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2547 (by decide)]
  rfl

theorem aux2548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2548 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2548 (by decide)]
  rfl

theorem aux2549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2549 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2549 (by decide)]
  rfl

theorem aux2550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2550 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2550 (by decide)]
  rfl

theorem aux2551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2551 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2551 (by decide)]
  rfl

theorem aux2552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2552 (by decide)]
  rfl

theorem aux2553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2553 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2553 (by decide)]
  rfl

theorem aux2554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2554 (by decide)]
  rfl

theorem aux2555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2555 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2555 (by decide)]
  rfl

theorem aux2556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2556 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2556 (by decide)]
  rfl

theorem aux2557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2557 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2557 (by decide)]
  rfl

theorem aux2558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2558 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2558 (by decide)]
  rfl

theorem aux2559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2559 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2559 (by decide)]
  rfl

theorem aux2560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2560 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2560 (by decide)]
  rfl

theorem aux2564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2564 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2564 (by decide)]
  rfl

theorem aux2566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2566 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2566 (by decide)]
  rfl

theorem aux2568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2568 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2568 (by decide)]
  rfl

theorem aux2570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2570 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2570 (by decide)]
  rfl

theorem aux2572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2572 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2572 (by decide)]
  rfl

theorem aux2574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2574 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2574 (by decide)]
  rfl

theorem aux2576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2576 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2576 (by decide)]
  rfl

theorem aux2578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2578 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2578 (by decide)]
  rfl

theorem aux2580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2580 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2580 (by decide)]
  rfl

theorem aux2582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2582 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2582 (by decide)]
  rfl

theorem aux2584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2584 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2584 (by decide)]
  rfl

theorem aux2586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2586 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2586 (by decide)]
  rfl

theorem aux2588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2588 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2588 (by decide)]
  rfl

theorem aux2590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2590 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2590 (by decide)]
  rfl

theorem aux2592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2592 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2592 (by decide)]
  rfl

theorem aux2594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2594 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2594 (by decide)]
  rfl

theorem aux2596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2596 (by decide)]
  rfl

theorem aux2598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2598 (by decide)]
  rfl

theorem aux2600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2600 (by decide)]
  rfl

theorem aux2602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2602 (by decide)]
  rfl

theorem aux2604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2604 (by decide)]
  rfl

theorem aux2606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2606 (by decide)]
  rfl

theorem aux2608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2608 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2608 (by decide)]
  rfl

theorem aux2610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2610 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2610 (by decide)]
  rfl

theorem aux2612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2612 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2612 (by decide)]
  rfl

theorem aux2614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2614 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2614 (by decide)]
  rfl

theorem aux2616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2616 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2616 (by decide)]
  rfl

theorem aux2618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2618 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2618 (by decide)]
  rfl

theorem aux2620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2620 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2620 (by decide)]
  rfl

theorem aux2622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2622 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2622 (by decide)]
  rfl

theorem aux2624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2624 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2624 (by decide)]
  rfl

theorem aux2626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2626 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2626 (by decide)]
  rfl

theorem aux2628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2628 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2628 (by decide)]
  rfl

theorem aux2630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2630 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2630 (by decide)]
  rfl

theorem aux2632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2632 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2632 (by decide)]
  rfl

theorem aux2634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2634 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2634 (by decide)]
  rfl

theorem aux2636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2636 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2636 (by decide)]
  rfl

theorem aux2638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2638 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2638 (by decide)]
  rfl

theorem aux2640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2640 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2640 (by decide)]
  rfl

theorem aux2642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2642 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2642 (by decide)]
  rfl

theorem aux2644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2644 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2644 (by decide)]
  rfl

theorem aux2646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2646 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2646 (by decide)]
  rfl

theorem aux2648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2648 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2648 (by decide)]
  rfl

theorem aux2650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2650 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2650 (by decide)]
  rfl

theorem aux2652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2652 (by decide)]
  rfl

theorem aux2654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2654 (by decide)]
  rfl

theorem aux2656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2656 (by decide)]
  rfl

theorem aux2658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2658 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2658 (by decide)]
  rfl

theorem aux2660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 2660 (by decide)]
  rfl

theorem aux3457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3457 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3457 (by decide)]
  rfl

theorem aux3458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3458 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3458 (by decide)]
  rfl

theorem aux3459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3459 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3459 (by decide)]
  rfl

theorem aux3460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3460 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3460 (by decide)]
  rfl

theorem aux3461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3461 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3461 (by decide)]
  rfl

theorem aux3462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3462 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3462 (by decide)]
  rfl

theorem aux3463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3463 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3463 (by decide)]
  rfl

theorem aux3464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3464 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3464 (by decide)]
  rfl

theorem aux3465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3465 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3465 (by decide)]
  rfl

theorem aux3466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3466 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3466 (by decide)]
  rfl

theorem aux3467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3467 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3467 (by decide)]
  rfl

theorem aux3468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3468 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3468 (by decide)]
  rfl

theorem aux3469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3469 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3469 (by decide)]
  rfl

theorem aux3470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3470 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3470 (by decide)]
  rfl

theorem aux3471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3471 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3471 (by decide)]
  rfl

theorem aux3472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3472 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3472 (by decide)]
  rfl

theorem aux3473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3473 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3473 (by decide)]
  rfl

theorem aux3474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3474 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3474 (by decide)]
  rfl

theorem aux3475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3475 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3475 (by decide)]
  rfl

theorem aux3476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3476 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3476 (by decide)]
  rfl

theorem aux3477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3477 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3477 (by decide)]
  rfl

theorem aux3478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3478 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3478 (by decide)]
  rfl

theorem aux3479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3479 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3479 (by decide)]
  rfl

theorem aux3480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3480 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3480 (by decide)]
  rfl

theorem aux3481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3481 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3481 (by decide)]
  rfl

theorem aux3482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3482 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3482 (by decide)]
  rfl

theorem aux3483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3483 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3483 (by decide)]
  rfl

theorem aux3484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3484 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3484 (by decide)]
  rfl

theorem aux3485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3485 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3485 (by decide)]
  rfl

theorem aux3486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3486 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3486 (by decide)]
  rfl

theorem aux3487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3487 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3487 (by decide)]
  rfl

theorem aux3488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3488 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3488 (by decide)]
  rfl

theorem aux3489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3489 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3489 (by decide)]
  rfl

theorem aux3490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3490 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3490 (by decide)]
  rfl

theorem aux3491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3491 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3491 (by decide)]
  rfl

theorem aux3492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3492 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3492 (by decide)]
  rfl

theorem aux3493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3493 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3493 (by decide)]
  rfl

theorem aux3494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3494 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3494 (by decide)]
  rfl

theorem aux3495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3495 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3495 (by decide)]
  rfl

theorem aux3496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3496 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3496 (by decide)]
  rfl

theorem aux3497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3497 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3497 (by decide)]
  rfl

theorem aux3498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3498 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3498 (by decide)]
  rfl

theorem aux3499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3499 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3499 (by decide)]
  rfl

theorem aux3500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3500 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3500 (by decide)]
  rfl

theorem aux3501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3501 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3501 (by decide)]
  rfl

theorem aux3502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3502 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3502 (by decide)]
  rfl

theorem aux3503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3503 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3503 (by decide)]
  rfl

theorem aux3504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3504 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3504 (by decide)]
  rfl

theorem aux3505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3505 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3505 (by decide)]
  rfl

theorem aux3506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3506 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3506 (by decide)]
  rfl

theorem aux3507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3507 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3507 (by decide)]
  rfl

theorem aux3508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3508 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3508 (by decide)]
  rfl

theorem aux3509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3509 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3509 (by decide)]
  rfl

theorem aux3510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3510 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3510 (by decide)]
  rfl

theorem aux3511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3511 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3511 (by decide)]
  rfl

theorem aux3512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3512 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3512 (by decide)]
  rfl

theorem aux3513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3513 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3513 (by decide)]
  rfl

theorem aux3514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3514 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3514 (by decide)]
  rfl

theorem aux3515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3515 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3515 (by decide)]
  rfl

theorem aux3516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3516 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3516 (by decide)]
  rfl

theorem aux3517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3517 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3517 (by decide)]
  rfl

theorem aux3518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3518 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3518 (by decide)]
  rfl

theorem aux3519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3519 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3519 (by decide)]
  rfl

theorem aux3520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3520 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3520 (by decide)]
  rfl

theorem aux3521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3521 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3521 (by decide)]
  rfl

theorem aux3522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3522 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3522 (by decide)]
  rfl

theorem aux3523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3523 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3523 (by decide)]
  rfl

theorem aux3524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3524 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3524 (by decide)]
  rfl

theorem aux3525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3525 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3525 (by decide)]
  rfl

theorem aux3526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3526 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3526 (by decide)]
  rfl

theorem aux3527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3527 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3527 (by decide)]
  rfl

theorem aux3528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3528 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3528 (by decide)]
  rfl

theorem aux3529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3529 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3529 (by decide)]
  rfl

theorem aux3530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3530 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3530 (by decide)]
  rfl

theorem aux3531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3531 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3531 (by decide)]
  rfl

theorem aux3532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3532 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3532 (by decide)]
  rfl

theorem aux3533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3533 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3533 (by decide)]
  rfl

theorem aux3534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3534 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3534 (by decide)]
  rfl

theorem aux3535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3535 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3535 (by decide)]
  rfl

theorem aux3536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3536 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3536 (by decide)]
  rfl

theorem aux3537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3537 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3537 (by decide)]
  rfl

theorem aux3538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3538 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3538 (by decide)]
  rfl

theorem aux3539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3539 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3539 (by decide)]
  rfl

theorem aux3540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3540 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3540 (by decide)]
  rfl

theorem aux3541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3541 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3541 (by decide)]
  rfl

theorem aux3542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3542 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3542 (by decide)]
  rfl

theorem aux3543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3543 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3543 (by decide)]
  rfl

theorem aux3544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3544 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3544 (by decide)]
  rfl

theorem aux3545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3545 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3545 (by decide)]
  rfl

theorem aux3546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3546 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3546 (by decide)]
  rfl

theorem aux3547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3547 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3547 (by decide)]
  rfl

theorem aux3548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3548 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3548 (by decide)]
  rfl

theorem aux3549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3549 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3549 (by decide)]
  rfl

theorem aux3550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3550 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3550 (by decide)]
  rfl

theorem aux3551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3551 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3551 (by decide)]
  rfl

theorem aux3552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3552 (by decide)]
  rfl

theorem aux3553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3553 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3553 (by decide)]
  rfl

theorem aux3554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3554 (by decide)]
  rfl

theorem aux3771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3771 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3771 (by decide)]
  rfl

theorem aux3772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3772 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3772 (by decide)]
  rfl

theorem aux3773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3773 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3773 (by decide)]
  rfl

theorem aux3774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3774 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3774 (by decide)]
  rfl

theorem aux3775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3775 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3775 (by decide)]
  rfl

theorem aux3776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3776 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3776 (by decide)]
  rfl

theorem aux3777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3777 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3777 (by decide)]
  rfl

theorem aux3778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3778 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3778 (by decide)]
  rfl

theorem aux3779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3779 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3779 (by decide)]
  rfl

theorem aux3780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3780 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3780 (by decide)]
  rfl

theorem aux3781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3781 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3781 (by decide)]
  rfl

theorem aux3782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3782 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3782 (by decide)]
  rfl

theorem aux3783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3783 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3783 (by decide)]
  rfl

theorem aux3784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3784 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3784 (by decide)]
  rfl

theorem aux3785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3785 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3785 (by decide)]
  rfl

theorem aux3786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3786 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3786 (by decide)]
  rfl

theorem aux3787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3787 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3787 (by decide)]
  rfl

theorem aux3788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3788 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3788 (by decide)]
  rfl

theorem aux3789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3789 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3789 (by decide)]
  rfl

theorem aux3790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3790 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3790 (by decide)]
  rfl

theorem aux3791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3791 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3791 (by decide)]
  rfl

theorem aux3792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3792 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3792 (by decide)]
  rfl

theorem aux3793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3793 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3793 (by decide)]
  rfl

theorem aux3794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3794 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3794 (by decide)]
  rfl

theorem aux3795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3795 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3795 (by decide)]
  rfl

theorem aux3796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3796 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3796 (by decide)]
  rfl

theorem aux3797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3797 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3797 (by decide)]
  rfl

theorem aux3798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3798 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3798 (by decide)]
  rfl

theorem aux3799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3799 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3799 (by decide)]
  rfl

theorem aux3800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3800 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3800 (by decide)]
  rfl

theorem aux3801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3801 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3801 (by decide)]
  rfl

theorem aux3802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3802 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3802 (by decide)]
  rfl

theorem aux3803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3803 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3803 (by decide)]
  rfl

theorem aux3804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3804 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3804 (by decide)]
  rfl

theorem aux3805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3805 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3805 (by decide)]
  rfl

theorem aux3806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3806 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3806 (by decide)]
  rfl

theorem aux3807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3807 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3807 (by decide)]
  rfl

theorem aux3808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3808 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3808 (by decide)]
  rfl

theorem aux3809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3809 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3809 (by decide)]
  rfl

theorem aux3810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3810 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3810 (by decide)]
  rfl

theorem aux3811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3811 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3811 (by decide)]
  rfl

theorem aux3812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3812 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3812 (by decide)]
  rfl

theorem aux3813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3813 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3813 (by decide)]
  rfl

theorem aux3814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3814 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3814 (by decide)]
  rfl

theorem aux3815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3815 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3815 (by decide)]
  rfl

theorem aux3816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3816 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3816 (by decide)]
  rfl

theorem aux3817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3817 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3817 (by decide)]
  rfl

theorem aux3818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3818 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3818 (by decide)]
  rfl

theorem aux3819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3819 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3819 (by decide)]
  rfl

theorem aux3820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3820 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3820 (by decide)]
  rfl

theorem aux3821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3821 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3821 (by decide)]
  rfl

theorem aux3822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3822 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3822 (by decide)]
  rfl

theorem aux3823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3823 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3823 (by decide)]
  rfl

theorem aux3824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3824 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3824 (by decide)]
  rfl

theorem aux3825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3825 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3825 (by decide)]
  rfl

theorem aux3826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3826 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3826 (by decide)]
  rfl

theorem aux3827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3827 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3827 (by decide)]
  rfl

theorem aux3828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3828 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3828 (by decide)]
  rfl

theorem aux3829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3829 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3829 (by decide)]
  rfl

theorem aux3830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3830 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3830 (by decide)]
  rfl

theorem aux3831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3831 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3831 (by decide)]
  rfl

theorem aux3832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3832 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3832 (by decide)]
  rfl

theorem aux3833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3833 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3833 (by decide)]
  rfl

theorem aux3834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3834 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3834 (by decide)]
  rfl

theorem aux3835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3835 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3835 (by decide)]
  rfl

theorem aux3836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3836 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3836 (by decide)]
  rfl

theorem aux3837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3837 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3837 (by decide)]
  rfl

theorem aux3838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3838 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3838 (by decide)]
  rfl

theorem aux3839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3839 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3839 (by decide)]
  rfl

theorem aux3840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3840 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3840 (by decide)]
  rfl

theorem aux3841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3841 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3841 (by decide)]
  rfl

theorem aux3842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3842 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3842 (by decide)]
  rfl

theorem aux3843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3843 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3843 (by decide)]
  rfl

theorem aux3844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3844 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3844 (by decide)]
  rfl

theorem aux3845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3845 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3845 (by decide)]
  rfl

theorem aux3846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3846 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3846 (by decide)]
  rfl

theorem aux3847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3847 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3847 (by decide)]
  rfl

theorem aux3848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3848 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3848 (by decide)]
  rfl

theorem aux3849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3849 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3849 (by decide)]
  rfl

theorem aux3850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3850 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3850 (by decide)]
  rfl

theorem aux3851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3851 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3851 (by decide)]
  rfl

theorem aux3852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3852 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3852 (by decide)]
  rfl

theorem aux3853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3853 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3853 (by decide)]
  rfl

theorem aux3854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3854 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3854 (by decide)]
  rfl

theorem aux3855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3855 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3855 (by decide)]
  rfl

theorem aux3856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3856 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3856 (by decide)]
  rfl

theorem aux3857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3857 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3857 (by decide)]
  rfl

theorem aux3858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3858 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3858 (by decide)]
  rfl

theorem aux3859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3859 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3859 (by decide)]
  rfl

theorem aux3860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3860 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3860 (by decide)]
  rfl

theorem aux3861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3861 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3861 (by decide)]
  rfl

theorem aux3862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3862 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3862 (by decide)]
  rfl

theorem aux3863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3863 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3863 (by decide)]
  rfl

theorem aux3864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3864 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3864 (by decide)]
  rfl

theorem aux3865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3865 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3865 (by decide)]
  rfl

theorem aux3866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3866 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3866 (by decide)]
  rfl

theorem aux3867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3867 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3867 (by decide)]
  rfl

theorem aux3868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3868 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 3868 (by decide)]
  rfl

theorem aux4289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4289 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4289 (by decide)]
  rfl

theorem aux4290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4290 (by decide)]
  rfl

theorem aux4291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4291 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4291 (by decide)]
  rfl

theorem aux4292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4292 (by decide)]
  rfl

theorem aux4293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4293 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4293 (by decide)]
  rfl

theorem aux4294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4294 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4294 (by decide)]
  rfl

theorem aux4295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4295 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4295 (by decide)]
  rfl

theorem aux4296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4296 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4296 (by decide)]
  rfl

theorem aux4297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4297 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4297 (by decide)]
  rfl

theorem aux4298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4298 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4298 (by decide)]
  rfl

theorem aux4299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4299 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4299 (by decide)]
  rfl

theorem aux4300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4300 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4300 (by decide)]
  rfl

theorem aux4301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4301 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4301 (by decide)]
  rfl

theorem aux4302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4302 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4302 (by decide)]
  rfl

theorem aux4303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4303 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4303 (by decide)]
  rfl

theorem aux4304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4304 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4304 (by decide)]
  rfl

theorem aux4305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4305 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4305 (by decide)]
  rfl

theorem aux4306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4306 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4306 (by decide)]
  rfl

theorem aux4307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4307 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4307 (by decide)]
  rfl

theorem aux4308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4308 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4308 (by decide)]
  rfl

theorem aux4309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4309 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4309 (by decide)]
  rfl

theorem aux4310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4310 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4310 (by decide)]
  rfl

theorem aux4311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4311 (by decide)]
  rfl

theorem aux4312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4312 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4312 (by decide)]
  rfl

theorem aux4313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4313 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4313 (by decide)]
  rfl

theorem aux4314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4314 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4314 (by decide)]
  rfl

theorem aux4315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4315 (by decide)]
  rfl

theorem aux4316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4316 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4316 (by decide)]
  rfl

theorem aux4317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4317 (by decide)]
  rfl

theorem aux4318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4318 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4318 (by decide)]
  rfl

theorem aux4319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4319 (by decide)]
  rfl

theorem aux4320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4320 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4320 (by decide)]
  rfl

theorem aux4321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4321 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4321 (by decide)]
  rfl

theorem aux4322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4322 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4322 (by decide)]
  rfl

theorem aux4323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4323 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4323 (by decide)]
  rfl

theorem aux4324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4324 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4324 (by decide)]
  rfl

theorem aux4325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4325 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4325 (by decide)]
  rfl

theorem aux4326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4326 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4326 (by decide)]
  rfl

theorem aux4327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4327 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4327 (by decide)]
  rfl

theorem aux4328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4328 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4328 (by decide)]
  rfl

theorem aux4329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4329 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4329 (by decide)]
  rfl

theorem aux4330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4330 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4330 (by decide)]
  rfl

theorem aux4332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4332 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4332 (by decide)]
  rfl

theorem aux4334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4334 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4334 (by decide)]
  rfl

theorem aux4335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4335 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4335 (by decide)]
  rfl

theorem aux4336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4336 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4336 (by decide)]
  rfl

theorem aux4337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4337 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4337 (by decide)]
  rfl

theorem aux4338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4338 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4338 (by decide)]
  rfl

theorem aux4339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4339 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4339 (by decide)]
  rfl

theorem aux4340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4340 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4340 (by decide)]
  rfl

theorem aux4341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4341 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4341 (by decide)]
  rfl

theorem aux4342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4342 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4342 (by decide)]
  rfl

theorem aux4343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4343 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4343 (by decide)]
  rfl

theorem aux4344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4344 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4344 (by decide)]
  rfl

theorem aux4345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4345 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4345 (by decide)]
  rfl

theorem aux4346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4346 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4346 (by decide)]
  rfl

theorem aux4347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4347 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4347 (by decide)]
  rfl

theorem aux4348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4348 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4348 (by decide)]
  rfl

theorem aux4349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4349 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4349 (by decide)]
  rfl

theorem aux4350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4350 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4350 (by decide)]
  rfl

theorem aux4351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4351 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4351 (by decide)]
  rfl

theorem aux4352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4352 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4352 (by decide)]
  rfl

theorem aux4353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4353 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4353 (by decide)]
  rfl

theorem aux4354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4354 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4354 (by decide)]
  rfl

theorem aux4355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4355 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4355 (by decide)]
  rfl

theorem aux4356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4356 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4356 (by decide)]
  rfl

theorem aux4357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4357 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4357 (by decide)]
  rfl

theorem aux4358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4358 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 2]) pair_9 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4358 (by decide)]
  rfl

theorem aux4427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4427 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4427 (by decide)]
  rfl

theorem aux4428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4428 (by decide)]
  rfl

theorem aux4429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4429 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4429 (by decide)]
  rfl

theorem aux4430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4430 (by decide)]
  rfl

theorem aux4431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4431 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4431 (by decide)]
  rfl

theorem aux4432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4432 (by decide)]
  rfl

theorem aux4433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4433 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4433 (by decide)]
  rfl

theorem aux4434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4434 (by decide)]
  rfl

theorem aux4435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4435 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4435 (by decide)]
  rfl

theorem aux4436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4436 (by decide)]
  rfl

theorem aux4437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4437 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4437 (by decide)]
  rfl

theorem aux4438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4438 (by decide)]
  rfl

theorem aux4439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4439 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4439 (by decide)]
  rfl

theorem aux4440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4440 (by decide)]
  rfl

theorem aux4441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4441 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4441 (by decide)]
  rfl

theorem aux4442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4442 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4442 (by decide)]
  rfl

theorem aux4443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4443 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4443 (by decide)]
  rfl

theorem aux4444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4444 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4444 (by decide)]
  rfl

theorem aux4445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4445 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4445 (by decide)]
  rfl

theorem aux4446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4446 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4446 (by decide)]
  rfl

theorem aux4447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4447 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4447 (by decide)]
  rfl

theorem aux4448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4448 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4448 (by decide)]
  rfl

theorem aux4449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4449 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4449 (by decide)]
  rfl

theorem aux4450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4450 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4450 (by decide)]
  rfl

theorem aux4451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4451 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4451 (by decide)]
  rfl

theorem aux4452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4452 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4452 (by decide)]
  rfl

theorem aux4453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4453 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4453 (by decide)]
  rfl

theorem aux4454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4454 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4454 (by decide)]
  rfl

theorem aux4455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4455 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4455 (by decide)]
  rfl

theorem aux4456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4456 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4456 (by decide)]
  rfl

theorem aux4457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4457 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4457 (by decide)]
  rfl

theorem aux4458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4458 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4458 (by decide)]
  rfl

theorem aux4459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4459 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4459 (by decide)]
  rfl

theorem aux4460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4460 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4460 (by decide)]
  rfl

theorem aux4461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4461 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4461 (by decide)]
  rfl

theorem aux4462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4462 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4462 (by decide)]
  rfl

theorem aux4463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4463 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4463 (by decide)]
  rfl

theorem aux4464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4464 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4464 (by decide)]
  rfl

theorem aux4465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4465 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4465 (by decide)]
  rfl

theorem aux4466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4466 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4466 (by decide)]
  rfl

theorem aux4467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4467 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4467 (by decide)]
  rfl

theorem aux4468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4468 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4468 (by decide)]
  rfl

theorem aux4469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4469 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4469 (by decide)]
  rfl

theorem aux4470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4470 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4470 (by decide)]
  rfl

theorem aux4471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4471 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4471 (by decide)]
  rfl

theorem aux4472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4472 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4472 (by decide)]
  rfl

theorem aux4473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4473 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4473 (by decide)]
  rfl

theorem aux4474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4474 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4474 (by decide)]
  rfl

theorem aux4475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4475 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4475 (by decide)]
  rfl

theorem aux4476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4476 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4476 (by decide)]
  rfl

theorem aux4477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4477 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4477 (by decide)]
  rfl

theorem aux4478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4478 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4478 (by decide)]
  rfl

theorem aux4479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4479 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4479 (by decide)]
  rfl

theorem aux4480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4480 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4480 (by decide)]
  rfl

theorem aux4481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4481 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4481 (by decide)]
  rfl

theorem aux4482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4482 (by decide)]
  rfl

theorem aux4483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4483 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4483 (by decide)]
  rfl

theorem aux4484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4484 (by decide)]
  rfl

theorem aux4485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4485 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4485 (by decide)]
  rfl

theorem aux4486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4486 (by decide)]
  rfl

theorem aux4487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4487 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4487 (by decide)]
  rfl

theorem aux4488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4488 (by decide)]
  rfl

theorem aux4489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4489 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4489 (by decide)]
  rfl

theorem aux4490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4490 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4490 (by decide)]
  rfl

theorem aux4491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4491 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4491 (by decide)]
  rfl

theorem aux4492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4492 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4492 (by decide)]
  rfl

theorem aux4493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4493 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4493 (by decide)]
  rfl

theorem aux4494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4494 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4494 (by decide)]
  rfl

theorem aux4495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4495 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4495 (by decide)]
  rfl

theorem aux4496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4496 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4496 (by decide)]
  rfl

theorem aux4497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4497 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4497 (by decide)]
  rfl

theorem aux4498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4498 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4498 (by decide)]
  rfl

theorem aux4499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4499 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4499 (by decide)]
  rfl

theorem aux4500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4500 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4500 (by decide)]
  rfl

theorem aux4501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4501 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4501 (by decide)]
  rfl

theorem aux4502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4502 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4502 (by decide)]
  rfl

theorem aux4503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4503 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278532) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4503 (by decide)]
  rfl

theorem aux4504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4504 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278532) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4504 (by decide)]
  rfl

theorem aux4505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4505 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4505 (by decide)]
  rfl

theorem aux4506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4506 (by decide)]
  rfl

theorem aux4615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4615 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4615 (by decide)]
  rfl

theorem aux4616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4616 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4616 (by decide)]
  rfl

theorem aux4617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4617 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4617 (by decide)]
  rfl

theorem aux4618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4618 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4618 (by decide)]
  rfl

theorem aux4619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4619 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4619 (by decide)]
  rfl

theorem aux4620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4620 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4620 (by decide)]
  rfl

theorem aux4621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4621 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4621 (by decide)]
  rfl

theorem aux4622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4622 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4622 (by decide)]
  rfl

theorem aux4623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4623 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4623 (by decide)]
  rfl

theorem aux4624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4624 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4624 (by decide)]
  rfl

theorem aux4625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4625 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4625 (by decide)]
  rfl

theorem aux4626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4626 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4626 (by decide)]
  rfl

theorem aux4627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4627 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4627 (by decide)]
  rfl

theorem aux4628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4628 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4628 (by decide)]
  rfl

theorem aux4629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4629 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4629 (by decide)]
  rfl

theorem aux4630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4630 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4630 (by decide)]
  rfl

theorem aux4631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4631 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4631 (by decide)]
  rfl

theorem aux4632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4632 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4632 (by decide)]
  rfl

theorem aux4633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4633 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4633 (by decide)]
  rfl

theorem aux4634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4634 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4634 (by decide)]
  rfl

theorem aux4635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4635 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4635 (by decide)]
  rfl

theorem aux4636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4636 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4636 (by decide)]
  rfl

theorem aux4637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4637 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4637 (by decide)]
  rfl

theorem aux4638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4638 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4638 (by decide)]
  rfl

theorem aux4639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4639 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4639 (by decide)]
  rfl

theorem aux4640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4640 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4640 (by decide)]
  rfl

theorem aux4641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4641 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4641 (by decide)]
  rfl

theorem aux4642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4642 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4642 (by decide)]
  rfl

theorem aux4643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4643 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4643 (by decide)]
  rfl

theorem aux4644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4644 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4644 (by decide)]
  rfl

theorem aux4645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4645 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4645 (by decide)]
  rfl

theorem aux4646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4646 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4646 (by decide)]
  rfl

theorem aux4647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4647 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4647 (by decide)]
  rfl

theorem aux4648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4648 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4648 (by decide)]
  rfl

theorem aux4649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4649 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4649 (by decide)]
  rfl

theorem aux4650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4650 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4650 (by decide)]
  rfl

theorem aux4651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4651 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4651 (by decide)]
  rfl

theorem aux4652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4652 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4652 (by decide)]
  rfl

theorem aux4653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4653 (by decide)]
  rfl

theorem aux4654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4654 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4654 (by decide)]
  rfl

theorem aux4655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4655 (by decide)]
  rfl

theorem aux4656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4656 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4656 (by decide)]
  rfl

theorem aux4657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4657 (by decide)]
  rfl

theorem aux4658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4658 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4658 (by decide)]
  rfl

theorem aux4659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4659 (by decide)]
  rfl

theorem aux4660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4660 (by decide)]
  rfl

theorem aux4661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4661 (by decide)]
  rfl

theorem aux4662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4662 (by decide)]
  rfl

theorem aux4663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4663 (by decide)]
  rfl

theorem aux4664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4664 (by decide)]
  rfl

theorem aux4665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4665 (by decide)]
  rfl

theorem aux4666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4666 (by decide)]
  rfl

theorem aux4667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4667 (by decide)]
  rfl

theorem aux4668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4668 (by decide)]
  rfl

theorem aux4669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4669 (by decide)]
  rfl

theorem aux4670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 2]) pair_11 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4670 (by decide)]
  rfl

theorem aux4771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4771 (by decide)]
  rfl

theorem aux4772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4772 (by decide)]
  rfl

theorem aux4773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4773 (by decide)]
  rfl

theorem aux4774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4774 (by decide)]
  rfl

theorem aux4775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4775 (by decide)]
  rfl

theorem aux4776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4776 (by decide)]
  rfl

theorem aux4777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4777 (by decide)]
  rfl

theorem aux4778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4778 (by decide)]
  rfl

theorem aux4779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4779 (by decide)]
  rfl

theorem aux4780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4780 (by decide)]
  rfl

theorem aux4781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4781 (by decide)]
  rfl

theorem aux4782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4782 (by decide)]
  rfl

theorem aux4783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4783 (by decide)]
  rfl

theorem aux4784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4784 (by decide)]
  rfl

theorem aux4785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4785 (by decide)]
  rfl

theorem aux4786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4786 (by decide)]
  rfl

theorem aux4787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4787 (by decide)]
  rfl

theorem aux4788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4788 (by decide)]
  rfl

theorem aux4789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4789 (by decide)]
  rfl

theorem aux4790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4790 (by decide)]
  rfl

theorem aux4791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4791 (by decide)]
  rfl

theorem aux4792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4792 (by decide)]
  rfl

theorem aux4793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4793 (by decide)]
  rfl

theorem aux4794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4794 (by decide)]
  rfl

theorem aux4795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4795 (by decide)]
  rfl

theorem aux4796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4796 (by decide)]
  rfl

theorem aux4797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4797 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4797 (by decide)]
  rfl

theorem aux4798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4798 (by decide)]
  rfl

theorem aux4799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4799 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4799 (by decide)]
  rfl

theorem aux4800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4800 (by decide)]
  rfl

theorem aux4801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4801 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4801 (by decide)]
  rfl

theorem aux4802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4802 (by decide)]
  rfl

theorem aux4803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4803 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4803 (by decide)]
  rfl

theorem aux4804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4804 (by decide)]
  rfl

theorem aux4805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4805 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4805 (by decide)]
  rfl

theorem aux4806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4806 (by decide)]
  rfl

theorem aux4807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4807 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4807 (by decide)]
  rfl

theorem aux4808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4808 (by decide)]
  rfl

theorem aux4809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4809 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4809 (by decide)]
  rfl

theorem aux4810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4810 (by decide)]
  rfl

theorem aux4811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4811 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4811 (by decide)]
  rfl

theorem aux4812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4812 (by decide)]
  rfl

theorem aux4813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4813 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4813 (by decide)]
  rfl

theorem aux4814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4814 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4814 (by decide)]
  rfl

theorem aux4815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4815 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4815 (by decide)]
  rfl

theorem aux4816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4816 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4816 (by decide)]
  rfl

theorem aux4817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4817 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4817 (by decide)]
  rfl

theorem aux4818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4818 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4818 (by decide)]
  rfl

theorem aux4819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4819 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4819 (by decide)]
  rfl

theorem aux4820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4820 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4820 (by decide)]
  rfl

theorem aux4821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4821 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4821 (by decide)]
  rfl

theorem aux4822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4822 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4822 (by decide)]
  rfl

theorem aux4823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4823 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4823 (by decide)]
  rfl

theorem aux4824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4824 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4824 (by decide)]
  rfl

theorem aux4825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4825 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4825 (by decide)]
  rfl

theorem aux4826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4826 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4826 (by decide)]
  rfl

theorem aux4832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4832 (by decide)]
  rfl

theorem aux4834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4834 (by decide)]
  rfl

theorem aux4836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4836 (by decide)]
  rfl

theorem aux4838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 0, 2, 3, 3]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 4838 (by decide)]
  rfl

theorem aux5257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5257 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5257 (by decide)]
  rfl

theorem aux5258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5258 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5258 (by decide)]
  rfl

theorem aux5259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5259 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5259 (by decide)]
  rfl

theorem aux5260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5260 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5260 (by decide)]
  rfl

theorem aux5261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5261 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5261 (by decide)]
  rfl

theorem aux5262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5262 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5262 (by decide)]
  rfl

theorem aux5263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5263 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5263 (by decide)]
  rfl

theorem aux5264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5264 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5264 (by decide)]
  rfl

theorem aux5265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5265 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5265 (by decide)]
  rfl

theorem aux5266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5266 (by decide)]
  rfl

theorem aux5267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5267 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5267 (by decide)]
  rfl

theorem aux5268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5268 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5268 (by decide)]
  rfl

theorem aux5269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5269 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5269 (by decide)]
  rfl

theorem aux5270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5270 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5270 (by decide)]
  rfl

theorem aux5271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5271 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5271 (by decide)]
  rfl

theorem aux5272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5272 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5272 (by decide)]
  rfl

theorem aux5273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5273 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5273 (by decide)]
  rfl

theorem aux5274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5274 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5274 (by decide)]
  rfl

theorem aux5275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5275 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5275 (by decide)]
  rfl

theorem aux5276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5276 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5276 (by decide)]
  rfl

theorem aux5277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5277 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5277 (by decide)]
  rfl

theorem aux5278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5278 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5278 (by decide)]
  rfl

theorem aux5279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5279 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5279 (by decide)]
  rfl

theorem aux5280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5280 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5280 (by decide)]
  rfl

theorem aux5281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5281 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5281 (by decide)]
  rfl

theorem aux5282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5282 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5282 (by decide)]
  rfl

theorem aux5283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5283 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5283 (by decide)]
  rfl

theorem aux5284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5284 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5284 (by decide)]
  rfl

theorem aux5285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5285 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5285 (by decide)]
  rfl

theorem aux5286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5286 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5286 (by decide)]
  rfl

theorem aux5287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5287 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5287 (by decide)]
  rfl

theorem aux5288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5288 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5288 (by decide)]
  rfl

theorem aux5289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5289 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5289 (by decide)]
  rfl

theorem aux5290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5290 (by decide)]
  rfl

theorem aux5291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5291 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5291 (by decide)]
  rfl

theorem aux5292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5292 (by decide)]
  rfl

theorem aux5293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5293 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5293 (by decide)]
  rfl

theorem aux5294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5294 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5294 (by decide)]
  rfl

theorem aux5295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5295 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5295 (by decide)]
  rfl

theorem aux5296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5296 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5296 (by decide)]
  rfl

theorem aux5297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5297 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5297 (by decide)]
  rfl

theorem aux5298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5298 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5298 (by decide)]
  rfl

theorem aux5299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5299 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5299 (by decide)]
  rfl

theorem aux5300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5300 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5300 (by decide)]
  rfl

theorem aux5301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5301 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5301 (by decide)]
  rfl

theorem aux5302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5302 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5302 (by decide)]
  rfl

theorem aux5303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5303 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5303 (by decide)]
  rfl

theorem aux5304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5304 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5304 (by decide)]
  rfl

theorem aux5305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5305 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5305 (by decide)]
  rfl

theorem aux5306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5306 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5306 (by decide)]
  rfl

theorem aux5307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5307 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5307 (by decide)]
  rfl

theorem aux5308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5308 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5308 (by decide)]
  rfl

theorem aux5309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5309 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5309 (by decide)]
  rfl

theorem aux5310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5310 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5310 (by decide)]
  rfl

theorem aux5311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5311 (by decide)]
  rfl

theorem aux5312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5312 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5312 (by decide)]
  rfl

theorem aux5408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5408 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5408 (by decide)]
  rfl

theorem aux5410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5410 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5410 (by decide)]
  rfl

theorem aux5412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5412 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5412 (by decide)]
  rfl

theorem aux5414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5414 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5414 (by decide)]
  rfl

theorem aux5416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5416 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5416 (by decide)]
  rfl

theorem aux5418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5418 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5418 (by decide)]
  rfl

theorem aux5420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5420 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5420 (by decide)]
  rfl

theorem aux5422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5422 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5422 (by decide)]
  rfl

theorem aux5424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5424 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5424 (by decide)]
  rfl

theorem aux5426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5426 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5426 (by decide)]
  rfl

theorem aux5428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5428 (by decide)]
  rfl

theorem aux5430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5430 (by decide)]
  rfl

theorem aux5432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5432 (by decide)]
  rfl

theorem aux5434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5434 (by decide)]
  rfl

theorem aux5436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5436 (by decide)]
  rfl

theorem aux5438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5438 (by decide)]
  rfl

theorem aux5440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5440 (by decide)]
  rfl

theorem aux5442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5442 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5442 (by decide)]
  rfl

theorem aux5444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5444 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5444 (by decide)]
  rfl

theorem aux5446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5446 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5446 (by decide)]
  rfl

theorem aux5448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5448 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5448 (by decide)]
  rfl

theorem aux5450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5450 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5450 (by decide)]
  rfl

theorem aux5452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5452 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5452 (by decide)]
  rfl

theorem aux5454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5454 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5454 (by decide)]
  rfl

theorem aux5456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5456 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5456 (by decide)]
  rfl

theorem aux5458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5458 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5458 (by decide)]
  rfl

theorem aux5460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5460 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5460 (by decide)]
  rfl

theorem aux5462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5462 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_8 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5462 (by decide)]
  rfl

theorem aux5549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5549 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5549 (by decide)]
  rfl

theorem aux5551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5551 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5551 (by decide)]
  rfl

theorem aux5553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5553 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5553 (by decide)]
  rfl

theorem aux5555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5555 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5555 (by decide)]
  rfl

theorem aux5557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5557 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5557 (by decide)]
  rfl

theorem aux5559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5559 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5559 (by decide)]
  rfl

theorem aux5561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5561 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5561 (by decide)]
  rfl

theorem aux5563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5563 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5563 (by decide)]
  rfl

theorem aux5565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5565 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5565 (by decide)]
  rfl

theorem aux5567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5567 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5567 (by decide)]
  rfl

theorem aux5569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5569 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5569 (by decide)]
  rfl

theorem aux5571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5571 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 3, 4]) pair_12 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5571 (by decide)]
  rfl

theorem aux5831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5831 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5831 (by decide)]
  rfl

theorem aux5832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5832 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5832 (by decide)]
  rfl

theorem aux5833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5833 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5833 (by decide)]
  rfl

theorem aux5834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5834 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5834 (by decide)]
  rfl

theorem aux5835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5835 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5835 (by decide)]
  rfl

theorem aux5836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5836 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5836 (by decide)]
  rfl

theorem aux5837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5837 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5837 (by decide)]
  rfl

theorem aux5838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5838 (by decide)]
  rfl

theorem aux5839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5839 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5839 (by decide)]
  rfl

theorem aux5840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5840 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5840 (by decide)]
  rfl

theorem aux5841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5841 (by decide)]
  rfl

theorem aux5842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5842 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5842 (by decide)]
  rfl

theorem aux5843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5843 (by decide)]
  rfl

theorem aux5844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5844 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5844 (by decide)]
  rfl

theorem aux5845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5845 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5845 (by decide)]
  rfl

theorem aux5846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5846 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5846 (by decide)]
  rfl

theorem aux5847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5847 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5847 (by decide)]
  rfl

theorem aux5848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5848 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5848 (by decide)]
  rfl

theorem aux5849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5849 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5849 (by decide)]
  rfl

theorem aux5850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5850 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5850 (by decide)]
  rfl

theorem aux5851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5851 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5851 (by decide)]
  rfl

theorem aux5852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5852 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5852 (by decide)]
  rfl

theorem aux5853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5853 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5853 (by decide)]
  rfl

theorem aux5854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5854 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5854 (by decide)]
  rfl

theorem aux5855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5855 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5855 (by decide)]
  rfl

theorem aux5856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5856 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5856 (by decide)]
  rfl

theorem aux5857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5857 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5857 (by decide)]
  rfl

theorem aux5858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5858 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5858 (by decide)]
  rfl

theorem aux5859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5859 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5859 (by decide)]
  rfl

theorem aux5860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5860 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5860 (by decide)]
  rfl

theorem aux5861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5861 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5861 (by decide)]
  rfl

theorem aux5862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5862 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5862 (by decide)]
  rfl

theorem aux5863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5863 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5863 (by decide)]
  rfl

theorem aux5864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5864 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5864 (by decide)]
  rfl

theorem aux5865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5865 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5865 (by decide)]
  rfl

theorem aux5866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5866 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5866 (by decide)]
  rfl

theorem aux5867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5867 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5867 (by decide)]
  rfl

theorem aux5868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5868 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5868 (by decide)]
  rfl

theorem aux5869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5869 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5869 (by decide)]
  rfl

theorem aux5870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5870 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5870 (by decide)]
  rfl

theorem aux5871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5871 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5871 (by decide)]
  rfl

theorem aux5872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5872 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5872 (by decide)]
  rfl

theorem aux5873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5873 (by decide)]
  rfl

theorem aux5874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5874 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5874 (by decide)]
  rfl

theorem aux5875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5875 (by decide)]
  rfl

theorem aux5876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5876 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5876 (by decide)]
  rfl

theorem aux5877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5877 (by decide)]
  rfl

theorem aux5878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5878 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5878 (by decide)]
  rfl

theorem aux5879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5879 (by decide)]
  rfl

theorem aux5880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5880 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5880 (by decide)]
  rfl

theorem aux5881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5881 (by decide)]
  rfl

theorem aux5882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5882 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5882 (by decide)]
  rfl

theorem aux5883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5883 (by decide)]
  rfl

theorem aux5884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5884 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5884 (by decide)]
  rfl

theorem aux5885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5885 (by decide)]
  rfl

theorem aux5886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5886 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 3]) pair_7 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 5886 (by decide)]
  rfl

theorem aux6060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6060 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6060 (by decide)]
  rfl

theorem aux6062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6062 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6062 (by decide)]
  rfl

theorem aux6064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6064 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6064 (by decide)]
  rfl

theorem aux6066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6066 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6066 (by decide)]
  rfl

theorem aux6068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6068 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6068 (by decide)]
  rfl

theorem aux6070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6070 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6070 (by decide)]
  rfl

theorem aux6072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6072 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6072 (by decide)]
  rfl

theorem aux6074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6074 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6074 (by decide)]
  rfl

theorem aux6076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6076 (by decide)]
  rfl

theorem aux6078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6078 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6078 (by decide)]
  rfl

theorem aux6080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6080 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6080 (by decide)]
  rfl

theorem aux6082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6082 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6082 (by decide)]
  rfl

theorem aux6084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6084 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6084 (by decide)]
  rfl

theorem aux6086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6086 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6086 (by decide)]
  rfl

theorem aux6088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6088 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6088 (by decide)]
  rfl

theorem aux6090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6090 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6090 (by decide)]
  rfl

theorem aux6092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6092 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6092 (by decide)]
  rfl

theorem aux6094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6094 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6094 (by decide)]
  rfl

theorem aux6096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6096 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6096 (by decide)]
  rfl

theorem aux6098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6098 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6098 (by decide)]
  rfl

theorem aux6100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6100 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6100 (by decide)]
  rfl

theorem aux6102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6102 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6102 (by decide)]
  rfl

theorem aux6104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6104 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6104 (by decide)]
  rfl

theorem aux6106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6106 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6106 (by decide)]
  rfl

theorem aux6108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6108 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6108 (by decide)]
  rfl

theorem aux6110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6110 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6110 (by decide)]
  rfl

theorem aux6112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6112 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6112 (by decide)]
  rfl

theorem aux6114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6114 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 1, 2, 3, 4, 4]) pair_8 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6114 (by decide)]
  rfl

theorem aux6505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6505 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6505 (by decide)]
  rfl

theorem aux6506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6506 (by decide)]
  rfl

theorem aux6507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6507 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6507 (by decide)]
  rfl

theorem aux6508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6508 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6508 (by decide)]
  rfl

theorem aux6509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6509 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6509 (by decide)]
  rfl

theorem aux6510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6510 (by decide)]
  rfl

theorem aux6511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6511 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6511 (by decide)]
  rfl

theorem aux6512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6512 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6512 (by decide)]
  rfl

theorem aux6513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6513 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6513 (by decide)]
  rfl

theorem aux6514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6514 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6514 (by decide)]
  rfl

theorem aux6515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6515 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6515 (by decide)]
  rfl

theorem aux6516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6516 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6516 (by decide)]
  rfl

theorem aux6517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6517 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6517 (by decide)]
  rfl

theorem aux6518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6518 (by decide)]
  rfl

theorem aux6519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6519 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6519 (by decide)]
  rfl

theorem aux6520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6520 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6520 (by decide)]
  rfl

theorem aux6521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6521 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6521 (by decide)]
  rfl

theorem aux6522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6522 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6522 (by decide)]
  rfl

theorem aux6523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6523 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6523 (by decide)]
  rfl

theorem aux6524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6524 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6524 (by decide)]
  rfl

theorem aux6525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6525 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6525 (by decide)]
  rfl

theorem aux6526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6526 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6526 (by decide)]
  rfl

theorem aux6527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6527 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6527 (by decide)]
  rfl

theorem aux6528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6528 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6528 (by decide)]
  rfl

theorem aux6529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6529 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6529 (by decide)]
  rfl

theorem aux6530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6530 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6530 (by decide)]
  rfl

theorem aux6531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6531 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6531 (by decide)]
  rfl

theorem aux6532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6532 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6532 (by decide)]
  rfl

theorem aux6533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6533 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6533 (by decide)]
  rfl

theorem aux6534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6534 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6534 (by decide)]
  rfl

theorem aux6535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6535 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6535 (by decide)]
  rfl

theorem aux6536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6536 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6536 (by decide)]
  rfl

theorem aux6537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6537 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6537 (by decide)]
  rfl

theorem aux6538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6538 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6538 (by decide)]
  rfl

theorem aux6539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6539 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6539 (by decide)]
  rfl

theorem aux6540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6540 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6540 (by decide)]
  rfl

theorem aux6541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6541 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6541 (by decide)]
  rfl

theorem aux6542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6542 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6542 (by decide)]
  rfl

theorem aux6543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6543 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6543 (by decide)]
  rfl

theorem aux6544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6544 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6544 (by decide)]
  rfl

theorem aux6545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6545 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6545 (by decide)]
  rfl

theorem aux6546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6546 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6546 (by decide)]
  rfl

theorem aux6547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6547 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6547 (by decide)]
  rfl

theorem aux6548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6548 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6548 (by decide)]
  rfl

theorem aux6549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6549 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6549 (by decide)]
  rfl

theorem aux6550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6550 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6550 (by decide)]
  rfl

theorem aux6551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6551 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6551 (by decide)]
  rfl

theorem aux6552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6552 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6552 (by decide)]
  rfl

theorem aux6553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6553 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6553 (by decide)]
  rfl

theorem aux6554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6554 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6554 (by decide)]
  rfl

theorem aux6555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6555 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6555 (by decide)]
  rfl

theorem aux6556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6556 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6556 (by decide)]
  rfl

theorem aux6557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6557 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6557 (by decide)]
  rfl

theorem aux6558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6558 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6558 (by decide)]
  rfl

theorem aux6559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6559 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6559 (by decide)]
  rfl

theorem aux6560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6560 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 2]) pair_13 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6560 (by decide)]
  rfl

theorem aux6659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6659 (by decide)]
  rfl

theorem aux6660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6660 (by decide)]
  rfl

theorem aux6661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6661 (by decide)]
  rfl

theorem aux6662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6662 (by decide)]
  rfl

theorem aux6663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6663 (by decide)]
  rfl

theorem aux6664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6664 (by decide)]
  rfl

theorem aux6665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6665 (by decide)]
  rfl

theorem aux6666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6666 (by decide)]
  rfl

theorem aux6667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6667 (by decide)]
  rfl

theorem aux6668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6668 (by decide)]
  rfl

theorem aux6669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6669 (by decide)]
  rfl

theorem aux6670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6670 (by decide)]
  rfl

theorem aux6671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6671 (by decide)]
  rfl

theorem aux6672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6672 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6672 (by decide)]
  rfl

theorem aux6673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6673 (by decide)]
  rfl

theorem aux6674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6674 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6674 (by decide)]
  rfl

theorem aux6675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6675 (by decide)]
  rfl

theorem aux6676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6676 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6676 (by decide)]
  rfl

theorem aux6677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6677 (by decide)]
  rfl

theorem aux6678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6678 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6678 (by decide)]
  rfl

theorem aux6679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6679 (by decide)]
  rfl

theorem aux6680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6680 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6680 (by decide)]
  rfl

theorem aux6681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6681 (by decide)]
  rfl

theorem aux6682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6682 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6682 (by decide)]
  rfl

theorem aux6683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6683 (by decide)]
  rfl

theorem aux6684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6684 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6684 (by decide)]
  rfl

theorem aux6685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6685 (by decide)]
  rfl

theorem aux6686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6686 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6686 (by decide)]
  rfl

theorem aux6687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6687 (by decide)]
  rfl

theorem aux6688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6688 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6688 (by decide)]
  rfl

theorem aux6689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6689 (by decide)]
  rfl

theorem aux6690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6690 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6690 (by decide)]
  rfl

theorem aux6691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6691 (by decide)]
  rfl

theorem aux6692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6692 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6692 (by decide)]
  rfl

theorem aux6693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6693 (by decide)]
  rfl

theorem aux6694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6694 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6694 (by decide)]
  rfl

theorem aux6695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6695 (by decide)]
  rfl

theorem aux6696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6696 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6696 (by decide)]
  rfl

theorem aux6697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6697 (by decide)]
  rfl

theorem aux6698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6698 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6698 (by decide)]
  rfl

theorem aux6699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6699 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6699 (by decide)]
  rfl

theorem aux6700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6700 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6700 (by decide)]
  rfl

theorem aux6701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6701 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6701 (by decide)]
  rfl

theorem aux6702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6702 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6702 (by decide)]
  rfl

theorem aux6703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6703 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6703 (by decide)]
  rfl

theorem aux6704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6704 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6704 (by decide)]
  rfl

theorem aux6705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6705 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6705 (by decide)]
  rfl

theorem aux6706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6706 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6706 (by decide)]
  rfl

theorem aux6707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6707 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6707 (by decide)]
  rfl

theorem aux6708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6708 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6708 (by decide)]
  rfl

theorem aux6709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6709 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6709 (by decide)]
  rfl

theorem aux6710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6710 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6710 (by decide)]
  rfl

theorem aux6711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6711 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6711 (by decide)]
  rfl

theorem aux6712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6712 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6712 (by decide)]
  rfl

theorem aux6713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6713 (by decide)]
  rfl

theorem aux6714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6714 (by decide)]
  rfl

theorem aux6715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6715 (by decide)]
  rfl

theorem aux6716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6716 (by decide)]
  rfl

theorem aux6717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6717 (by decide)]
  rfl

theorem aux6718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6718 (by decide)]
  rfl

theorem aux6719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6719 (by decide)]
  rfl

theorem aux6720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6720 (by decide)]
  rfl

theorem aux6721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6721 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6721 (by decide)]
  rfl

theorem aux6722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6722 (by decide)]
  rfl

theorem aux6723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6723 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6723 (by decide)]
  rfl

theorem aux6724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6724 (by decide)]
  rfl

theorem aux6725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6725 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6725 (by decide)]
  rfl

theorem aux6726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6726 (by decide)]
  rfl

theorem aux6727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6727 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6727 (by decide)]
  rfl

theorem aux6728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6728 (by decide)]
  rfl

theorem aux6729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6729 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6729 (by decide)]
  rfl

theorem aux6730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6730 (by decide)]
  rfl

theorem aux6731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6731 (by decide)]
  rfl

theorem aux6732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6732 (by decide)]
  rfl

theorem aux6733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6733 (by decide)]
  rfl

theorem aux6734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6734 (by decide)]
  rfl

theorem aux6735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6735 (by decide)]
  rfl

theorem aux6736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6736 (by decide)]
  rfl

theorem aux6737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6737 (by decide)]
  rfl

theorem aux6738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6738 (by decide)]
  rfl

theorem aux6739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6739 (by decide)]
  rfl

theorem aux6740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6740 (by decide)]
  rfl

theorem aux6741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6741 (by decide)]
  rfl

theorem aux6742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6742 (by decide)]
  rfl

theorem aux6743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6743 (by decide)]
  rfl

theorem aux6744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6744 (by decide)]
  rfl

theorem aux6745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6745 (by decide)]
  rfl

theorem aux6746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6746 (by decide)]
  rfl

theorem aux6747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6747 (by decide)]
  rfl

theorem aux6748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6748 (by decide)]
  rfl

theorem aux6749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6749 (by decide)]
  rfl

theorem aux6750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6750 (by decide)]
  rfl

theorem aux6751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6751 (by decide)]
  rfl

theorem aux6752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6752 (by decide)]
  rfl

theorem aux6753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6753 (by decide)]
  rfl

theorem aux6754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6754 (by decide)]
  rfl

theorem aux6755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6755 (by decide)]
  rfl

theorem aux6756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6756 (by decide)]
  rfl

theorem aux6757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6757 (by decide)]
  rfl

theorem aux6758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6758 (by decide)]
  rfl

theorem aux6759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6759 (by decide)]
  rfl

theorem aux6760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6760 (by decide)]
  rfl

theorem aux6761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6761 (by decide)]
  rfl

theorem aux6762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6762 (by decide)]
  rfl

theorem aux6763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6763 (by decide)]
  rfl

theorem aux6764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6764 (by decide)]
  rfl

theorem aux6765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6765 (by decide)]
  rfl

theorem aux6766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6766 (by decide)]
  rfl

theorem aux6767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6767 (by decide)]
  rfl

theorem aux6768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6768 (by decide)]
  rfl

theorem aux6769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6769 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6769 (by decide)]
  rfl

theorem aux6770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6770 (by decide)]
  rfl

theorem aux6771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6771 (by decide)]
  rfl

theorem aux6772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6772 (by decide)]
  rfl

theorem aux6773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6773 (by decide)]
  rfl

theorem aux6774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6774 (by decide)]
  rfl

theorem aux6775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6775 (by decide)]
  rfl

theorem aux6776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6776 (by decide)]
  rfl

theorem aux6777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6777 (by decide)]
  rfl

theorem aux6778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6778 (by decide)]
  rfl

theorem aux6779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6779 (by decide)]
  rfl

theorem aux6780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6780 (by decide)]
  rfl

theorem aux6781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6781 (by decide)]
  rfl

theorem aux6782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6782 (by decide)]
  rfl

theorem aux6783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6783 (by decide)]
  rfl

theorem aux6784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6784 (by decide)]
  rfl

theorem aux6785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6785 (by decide)]
  rfl

theorem aux6786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6786 (by decide)]
  rfl

theorem aux6787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6787 (by decide)]
  rfl

theorem aux6788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6788 (by decide)]
  rfl

theorem aux6789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6789 (by decide)]
  rfl

theorem aux6790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6790 (by decide)]
  rfl

theorem aux6791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6791 (by decide)]
  rfl

theorem aux6792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6792 (by decide)]
  rfl

theorem aux6793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6793 (by decide)]
  rfl

theorem aux6794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6794 (by decide)]
  rfl

theorem aux6795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6795 (by decide)]
  rfl

theorem aux6796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6796 (by decide)]
  rfl

theorem aux6797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6797 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6797 (by decide)]
  rfl

theorem aux6798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6798 (by decide)]
  rfl

theorem aux6799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6799 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6799 (by decide)]
  rfl

theorem aux6800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6800 (by decide)]
  rfl

theorem aux6801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6801 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6801 (by decide)]
  rfl

theorem aux6802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6802 (by decide)]
  rfl

theorem aux6803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6803 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6803 (by decide)]
  rfl

theorem aux6804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6804 (by decide)]
  rfl

theorem aux6805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6805 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6805 (by decide)]
  rfl

theorem aux6806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6806 (by decide)]
  rfl

theorem aux6807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6807 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6807 (by decide)]
  rfl

theorem aux6808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6808 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6808 (by decide)]
  rfl

theorem aux6809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6809 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6809 (by decide)]
  rfl

theorem aux6810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6810 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6810 (by decide)]
  rfl

theorem aux6811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6811 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6811 (by decide)]
  rfl

theorem aux6812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6812 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6812 (by decide)]
  rfl

theorem aux6837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6837 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6837 (by decide)]
  rfl

theorem aux6838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6838 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6838 (by decide)]
  rfl

theorem aux6839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6839 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6839 (by decide)]
  rfl

theorem aux6840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6840 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6840 (by decide)]
  rfl

theorem aux6841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6841 (by decide)]
  rfl

theorem aux6842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6842 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6842 (by decide)]
  rfl

theorem aux6843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6843 (by decide)]
  rfl

theorem aux6844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6844 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6844 (by decide)]
  rfl

theorem aux6845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6845 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6845 (by decide)]
  rfl

theorem aux6846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6846 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6846 (by decide)]
  rfl

theorem aux6847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6847 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6847 (by decide)]
  rfl

theorem aux6848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6848 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6848 (by decide)]
  rfl

theorem aux6849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6849 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6849 (by decide)]
  rfl

theorem aux6850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6850 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6850 (by decide)]
  rfl

theorem aux6851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6851 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6851 (by decide)]
  rfl

theorem aux6852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6852 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6852 (by decide)]
  rfl

theorem aux6853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6853 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6853 (by decide)]
  rfl

theorem aux6854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6854 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6854 (by decide)]
  rfl

theorem aux6855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6855 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6855 (by decide)]
  rfl

theorem aux6856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6856 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6856 (by decide)]
  rfl

theorem aux6857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6857 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6857 (by decide)]
  rfl

theorem aux6858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6858 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6858 (by decide)]
  rfl

theorem aux6859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6859 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6859 (by decide)]
  rfl

theorem aux6860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6860 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6860 (by decide)]
  rfl

theorem aux6861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6861 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6861 (by decide)]
  rfl

theorem aux6862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6862 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6862 (by decide)]
  rfl

theorem aux6863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6863 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6863 (by decide)]
  rfl

theorem aux6864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6864 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6864 (by decide)]
  rfl

theorem aux6865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6865 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6865 (by decide)]
  rfl

theorem aux6866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6866 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6866 (by decide)]
  rfl

theorem aux6867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6867 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6867 (by decide)]
  rfl

theorem aux6868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6868 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6868 (by decide)]
  rfl

theorem aux6869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6869 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6869 (by decide)]
  rfl

theorem aux6870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6870 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6870 (by decide)]
  rfl

theorem aux6871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6871 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6871 (by decide)]
  rfl

theorem aux6872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6872 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6872 (by decide)]
  rfl

theorem aux6873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6873 (by decide)]
  rfl

theorem aux6874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6874 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6874 (by decide)]
  rfl

theorem aux6875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6875 (by decide)]
  rfl

theorem aux6876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6876 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6876 (by decide)]
  rfl

theorem aux6877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6877 (by decide)]
  rfl

theorem aux6878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6878 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6878 (by decide)]
  rfl

theorem aux6879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6879 (by decide)]
  rfl

theorem aux6880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6880 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6880 (by decide)]
  rfl

theorem aux6881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6881 (by decide)]
  rfl

theorem aux6882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6882 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6882 (by decide)]
  rfl

theorem aux6883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6883 (by decide)]
  rfl

theorem aux6884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6884 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6884 (by decide)]
  rfl

theorem aux6885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6885 (by decide)]
  rfl

theorem aux6886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6886 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6886 (by decide)]
  rfl

theorem aux6887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6887 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6887 (by decide)]
  rfl

theorem aux6888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6888 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6888 (by decide)]
  rfl

theorem aux6889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6889 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6889 (by decide)]
  rfl

theorem aux6890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6890 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6890 (by decide)]
  rfl

theorem aux6891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6891 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6891 (by decide)]
  rfl

theorem aux6892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6892 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6892 (by decide)]
  rfl

theorem aux6893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6893 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6893 (by decide)]
  rfl

theorem aux6894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6894 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6894 (by decide)]
  rfl

theorem aux6895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6895 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6895 (by decide)]
  rfl

theorem aux6896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6896 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6896 (by decide)]
  rfl

theorem aux6897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6897 (by decide)]
  rfl

theorem aux6898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6898 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6898 (by decide)]
  rfl

theorem aux6899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6899 (by decide)]
  rfl

theorem aux6900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6900 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6900 (by decide)]
  rfl

theorem aux6901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6901 (by decide)]
  rfl

theorem aux6902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6902 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6902 (by decide)]
  rfl

theorem aux6903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6903 (by decide)]
  rfl

theorem aux6904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6904 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6904 (by decide)]
  rfl

theorem aux6905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6905 (by decide)]
  rfl

theorem aux6906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6906 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6906 (by decide)]
  rfl

theorem aux6907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6907 (by decide)]
  rfl

theorem aux6908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6908 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6908 (by decide)]
  rfl

theorem aux6909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6909 (by decide)]
  rfl

theorem aux6910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6910 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6910 (by decide)]
  rfl

theorem aux6911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6911 (by decide)]
  rfl

theorem aux6912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6912 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6912 (by decide)]
  rfl

theorem aux6913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6913 (by decide)]
  rfl

theorem aux6914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6914 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6914 (by decide)]
  rfl

theorem aux6915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6915 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6915 (by decide)]
  rfl

theorem aux6916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6916 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6916 (by decide)]
  rfl

theorem aux6917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6917 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6917 (by decide)]
  rfl

theorem aux6918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6918 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6918 (by decide)]
  rfl

theorem aux6919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6919 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6919 (by decide)]
  rfl

theorem aux6920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6920 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6920 (by decide)]
  rfl

theorem aux6921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6921 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6921 (by decide)]
  rfl

theorem aux6922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6922 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6922 (by decide)]
  rfl

theorem aux6923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6923 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6923 (by decide)]
  rfl

theorem aux6924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6924 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6924 (by decide)]
  rfl

theorem aux6925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6925 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6925 (by decide)]
  rfl

theorem aux6926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6926 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6926 (by decide)]
  rfl

theorem aux6927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6927 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6927 (by decide)]
  rfl

theorem aux6928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6928 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6928 (by decide)]
  rfl

theorem aux6929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6929 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6929 (by decide)]
  rfl

theorem aux6930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6930 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6930 (by decide)]
  rfl

theorem aux6931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6931 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6931 (by decide)]
  rfl

theorem aux6932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6932 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6932 (by decide)]
  rfl

theorem aux6933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6933 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6933 (by decide)]
  rfl

theorem aux6934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6934 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 3, 4]) pair_15 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 6934 (by decide)]
  rfl

theorem aux7468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7468 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7468 (by decide)]
  rfl

theorem aux7470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7470 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7470 (by decide)]
  rfl

theorem aux7472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7472 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7472 (by decide)]
  rfl

theorem aux7474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7474 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7474 (by decide)]
  rfl

theorem aux7476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7476 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7476 (by decide)]
  rfl

theorem aux7478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7478 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7478 (by decide)]
  rfl

theorem aux7480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7480 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7480 (by decide)]
  rfl

theorem aux7482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7482 (by decide)]
  rfl

theorem aux7484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7484 (by decide)]
  rfl

theorem aux7486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7486 (by decide)]
  rfl

theorem aux7488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7488 (by decide)]
  rfl

theorem aux7490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7490 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7490 (by decide)]
  rfl

theorem aux7492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7492 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7492 (by decide)]
  rfl

theorem aux7494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7494 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7494 (by decide)]
  rfl

theorem aux7496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7496 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7496 (by decide)]
  rfl

theorem aux7498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7498 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7498 (by decide)]
  rfl

theorem aux7500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7500 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7500 (by decide)]
  rfl

theorem aux7502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7502 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7502 (by decide)]
  rfl

theorem aux7504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7504 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7504 (by decide)]
  rfl

theorem aux7506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7506 (by decide)]
  rfl

theorem aux7508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7508 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7508 (by decide)]
  rfl

theorem aux7510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7510 (by decide)]
  rfl

theorem aux7512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7512 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7512 (by decide)]
  rfl

theorem aux7514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7514 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7514 (by decide)]
  rfl

theorem aux7516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7516 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7516 (by decide)]
  rfl

theorem aux7518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7518 (by decide)]
  rfl

theorem aux7520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7520 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7520 (by decide)]
  rfl

theorem aux7522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7522 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 3]) pair_16 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7522 (by decide)]
  rfl

theorem aux7752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7752 (by decide)]
  rfl

theorem aux7754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7754 (by decide)]
  rfl

theorem aux7756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7756 (by decide)]
  rfl

theorem aux7758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7758 (by decide)]
  rfl

theorem aux7760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7760 (by decide)]
  rfl

theorem aux7762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7762 (by decide)]
  rfl

theorem aux7764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7764 (by decide)]
  rfl

theorem aux7766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7766 (by decide)]
  rfl

theorem aux7768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7768 (by decide)]
  rfl

theorem aux7770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7770 (by decide)]
  rfl

theorem aux7772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7772 (by decide)]
  rfl

theorem aux7774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7774 (by decide)]
  rfl

theorem aux7776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7776 (by decide)]
  rfl

theorem aux7778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7778 (by decide)]
  rfl

theorem aux7780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7780 (by decide)]
  rfl

theorem aux7782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7782 (by decide)]
  rfl

theorem aux7784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7784 (by decide)]
  rfl

theorem aux7786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7786 (by decide)]
  rfl

theorem aux7788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7788 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7788 (by decide)]
  rfl

theorem aux7790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7790 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7790 (by decide)]
  rfl

theorem aux7792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7792 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7792 (by decide)]
  rfl

theorem aux7794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7794 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7794 (by decide)]
  rfl

theorem aux7796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7796 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7796 (by decide)]
  rfl

theorem aux7798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7798 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7798 (by decide)]
  rfl

theorem aux7800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7800 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7800 (by decide)]
  rfl

theorem aux7802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7802 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7802 (by decide)]
  rfl

theorem aux7804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7804 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7804 (by decide)]
  rfl

theorem aux7806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7806 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 0, 3, 4, 4]) pair_17 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 7806 (by decide)]
  rfl

theorem aux8223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8223 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8223 (by decide)]
  rfl

theorem aux8224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8224 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8224 (by decide)]
  rfl

theorem aux8225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8225 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8225 (by decide)]
  rfl

theorem aux8226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8226 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8226 (by decide)]
  rfl

theorem aux8227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8227 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8227 (by decide)]
  rfl

theorem aux8228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8228 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8228 (by decide)]
  rfl

theorem aux8229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8229 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8229 (by decide)]
  rfl

theorem aux8230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8230 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8230 (by decide)]
  rfl

theorem aux8231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8231 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8231 (by decide)]
  rfl

theorem aux8232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8232 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8232 (by decide)]
  rfl

theorem aux8233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8233 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8233 (by decide)]
  rfl

theorem aux8234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8234 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8234 (by decide)]
  rfl

theorem aux8235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8235 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8235 (by decide)]
  rfl

theorem aux8236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8236 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8236 (by decide)]
  rfl

theorem aux8237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8237 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8237 (by decide)]
  rfl

theorem aux8238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8238 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8238 (by decide)]
  rfl

theorem aux8239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8239 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8239 (by decide)]
  rfl

theorem aux8240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8240 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8240 (by decide)]
  rfl

theorem aux8241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8241 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8241 (by decide)]
  rfl

theorem aux8242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8242 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8242 (by decide)]
  rfl

theorem aux8243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8243 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8243 (by decide)]
  rfl

theorem aux8244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8244 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8244 (by decide)]
  rfl

theorem aux8245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8245 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8245 (by decide)]
  rfl

theorem aux8246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8246 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8246 (by decide)]
  rfl

theorem aux8247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8247 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8247 (by decide)]
  rfl

theorem aux8248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8248 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8248 (by decide)]
  rfl

theorem aux8249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8249 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8249 (by decide)]
  rfl

theorem aux8250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8250 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8250 (by decide)]
  rfl

theorem aux8251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8251 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8251 (by decide)]
  rfl

theorem aux8252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8252 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8252 (by decide)]
  rfl

theorem aux8253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8253 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8253 (by decide)]
  rfl

theorem aux8254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8254 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8254 (by decide)]
  rfl

theorem aux8255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8255 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8255 (by decide)]
  rfl

theorem aux8256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8256 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8256 (by decide)]
  rfl

theorem aux8257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8257 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8257 (by decide)]
  rfl

theorem aux8258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8258 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8258 (by decide)]
  rfl

theorem aux8259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8259 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8259 (by decide)]
  rfl

theorem aux8260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8260 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8260 (by decide)]
  rfl

theorem aux8261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8261 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8261 (by decide)]
  rfl

theorem aux8262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8262 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8262 (by decide)]
  rfl

theorem aux8263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8263 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8263 (by decide)]
  rfl

theorem aux8264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8264 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8264 (by decide)]
  rfl

theorem aux8265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8265 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8265 (by decide)]
  rfl

theorem aux8266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8266 (by decide)]
  rfl

theorem aux8267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8267 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8267 (by decide)]
  rfl

theorem aux8268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8268 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8268 (by decide)]
  rfl

theorem aux8269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8269 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8269 (by decide)]
  rfl

theorem aux8270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8270 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8270 (by decide)]
  rfl

theorem aux8271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8271 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8271 (by decide)]
  rfl

theorem aux8272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8272 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8272 (by decide)]
  rfl

theorem aux8273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8273 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8273 (by decide)]
  rfl

theorem aux8274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8274 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8274 (by decide)]
  rfl

theorem aux8275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8275 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8275 (by decide)]
  rfl

theorem aux8276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8276 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8276 (by decide)]
  rfl

theorem aux8277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8277 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8277 (by decide)]
  rfl

theorem aux8278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8278 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 2]) pair_18 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8278 (by decide)]
  rfl

theorem aux8361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8361 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8361 (by decide)]
  rfl

theorem aux8363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8363 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8363 (by decide)]
  rfl

theorem aux8365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8365 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8365 (by decide)]
  rfl

theorem aux8367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8367 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8367 (by decide)]
  rfl

theorem aux8369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8369 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8369 (by decide)]
  rfl

theorem aux8371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8371 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8371 (by decide)]
  rfl

theorem aux8373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8373 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8373 (by decide)]
  rfl

theorem aux8375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8375 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8375 (by decide)]
  rfl

theorem aux8377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8377 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8377 (by decide)]
  rfl

theorem aux8379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8379 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8379 (by decide)]
  rfl

theorem aux8381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8381 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8381 (by decide)]
  rfl

theorem aux8383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8383 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8383 (by decide)]
  rfl

theorem aux8385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8385 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8385 (by decide)]
  rfl

theorem aux8387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8387 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8387 (by decide)]
  rfl

theorem aux8389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8389 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8389 (by decide)]
  rfl

theorem aux8391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8391 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8391 (by decide)]
  rfl

theorem aux8393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8393 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8393 (by decide)]
  rfl

theorem aux8395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8395 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8395 (by decide)]
  rfl

theorem aux8397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8397 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8397 (by decide)]
  rfl

theorem aux8399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8399 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8399 (by decide)]
  rfl

theorem aux8401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8401 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_19 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8401 (by decide)]
  rfl

theorem aux8505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8505 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8505 (by decide)]
  rfl

theorem aux8506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8506 (by decide)]
  rfl

theorem aux8507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8507 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8507 (by decide)]
  rfl

theorem aux8508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8508 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8508 (by decide)]
  rfl

theorem aux8509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8509 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8509 (by decide)]
  rfl

theorem aux8510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8510 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8510 (by decide)]
  rfl

theorem aux8511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8511 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8511 (by decide)]
  rfl

theorem aux8512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8512 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8512 (by decide)]
  rfl

theorem aux8513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8513 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8513 (by decide)]
  rfl

theorem aux8514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8514 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8514 (by decide)]
  rfl

theorem aux8515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8515 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8515 (by decide)]
  rfl

theorem aux8516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8516 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8516 (by decide)]
  rfl

theorem aux8517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8517 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8517 (by decide)]
  rfl

theorem aux8518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8518 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8518 (by decide)]
  rfl

theorem aux8519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8519 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8519 (by decide)]
  rfl

theorem aux8520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8520 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8520 (by decide)]
  rfl

theorem aux8521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8521 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8521 (by decide)]
  rfl

theorem aux8522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8522 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8522 (by decide)]
  rfl

theorem aux8523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8523 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8523 (by decide)]
  rfl

theorem aux8524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8524 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8524 (by decide)]
  rfl

theorem aux8525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8525 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8525 (by decide)]
  rfl

theorem aux8526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8526 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8526 (by decide)]
  rfl

theorem aux8527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8527 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8527 (by decide)]
  rfl

theorem aux8528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8528 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8528 (by decide)]
  rfl

theorem aux8529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8529 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8529 (by decide)]
  rfl

theorem aux8530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8530 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8530 (by decide)]
  rfl

theorem aux8531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8531 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8531 (by decide)]
  rfl

theorem aux8532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8532 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 8532 (by decide)]
  rfl

theorem aux9005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9005 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9005 (by decide)]
  rfl

theorem aux9007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9007 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9007 (by decide)]
  rfl

theorem aux9009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9009 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9009 (by decide)]
  rfl

theorem aux9011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9011 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9011 (by decide)]
  rfl

theorem aux9013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9013 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9013 (by decide)]
  rfl

theorem aux9015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9015 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9015 (by decide)]
  rfl

theorem aux9017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9017 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9017 (by decide)]
  rfl

theorem aux9019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9019 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9019 (by decide)]
  rfl

theorem aux9021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9021 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9021 (by decide)]
  rfl

theorem aux9023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9023 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9023 (by decide)]
  rfl

theorem aux9025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9025 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9025 (by decide)]
  rfl

theorem aux9027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9027 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9027 (by decide)]
  rfl

theorem aux9029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9029 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9029 (by decide)]
  rfl

theorem aux9031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9031 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9031 (by decide)]
  rfl

theorem aux9033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9033 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9033 (by decide)]
  rfl

theorem aux9035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9035 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9035 (by decide)]
  rfl

theorem aux9037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9037 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9037 (by decide)]
  rfl

theorem aux9039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9039 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9039 (by decide)]
  rfl

theorem aux9041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9041 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9041 (by decide)]
  rfl

theorem aux9043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9043 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9043 (by decide)]
  rfl

theorem aux9045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9045 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9045 (by decide)]
  rfl

theorem aux9047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9047 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9047 (by decide)]
  rfl

theorem aux9049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9049 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9049 (by decide)]
  rfl

theorem aux9051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9051 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9051 (by decide)]
  rfl

theorem aux9053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9053 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9053 (by decide)]
  rfl

theorem aux9055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9055 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9055 (by decide)]
  rfl

theorem aux9057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9057 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9057 (by decide)]
  rfl

theorem aux9059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9059 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 2]) pair_20 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9059 (by decide)]
  rfl

theorem aux9119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9119 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9119 (by decide)]
  rfl

theorem aux9121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9121 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9121 (by decide)]
  rfl

theorem aux9123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9123 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9123 (by decide)]
  rfl

theorem aux9125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9125 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9125 (by decide)]
  rfl

theorem aux9127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9127 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9127 (by decide)]
  rfl

theorem aux9129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9129 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9129 (by decide)]
  rfl

theorem aux9131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9131 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9131 (by decide)]
  rfl

theorem aux9133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9133 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9133 (by decide)]
  rfl

theorem aux9135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9135 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9135 (by decide)]
  rfl

theorem aux9137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9137 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9137 (by decide)]
  rfl

theorem aux9139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9139 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9139 (by decide)]
  rfl

theorem aux9141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9141 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9141 (by decide)]
  rfl

theorem aux9143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9143 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9143 (by decide)]
  rfl

theorem aux9145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9145 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9145 (by decide)]
  rfl

theorem aux9147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9147 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9147 (by decide)]
  rfl

theorem aux9149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9149 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9149 (by decide)]
  rfl

theorem aux9151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9151 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9151 (by decide)]
  rfl

theorem aux9153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9153 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9153 (by decide)]
  rfl

theorem aux9155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9155 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9155 (by decide)]
  rfl

theorem aux9157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9157 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9157 (by decide)]
  rfl

theorem aux9159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9159 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9159 (by decide)]
  rfl

theorem aux9161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9161 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9161 (by decide)]
  rfl

theorem aux9163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9163 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9163 (by decide)]
  rfl

theorem aux9165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9165 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9165 (by decide)]
  rfl

theorem aux9167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9167 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9167 (by decide)]
  rfl

theorem aux9169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9169 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9169 (by decide)]
  rfl

theorem aux9171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9171 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9171 (by decide)]
  rfl

theorem aux9173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9173 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9173 (by decide)]
  rfl

theorem aux9175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9175 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9175 (by decide)]
  rfl

theorem aux9177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9177 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9177 (by decide)]
  rfl

theorem aux9179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9179 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9179 (by decide)]
  rfl

theorem aux9181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9181 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9181 (by decide)]
  rfl

theorem aux9183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9183 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9183 (by decide)]
  rfl

theorem aux9185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9185 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9185 (by decide)]
  rfl

theorem aux9187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9187 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9187 (by decide)]
  rfl

theorem aux9189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9189 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9189 (by decide)]
  rfl

theorem aux9191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9191 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9191 (by decide)]
  rfl

theorem aux9193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9193 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9193 (by decide)]
  rfl

theorem aux9195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9195 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9195 (by decide)]
  rfl

theorem aux9197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9197 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9197 (by decide)]
  rfl

theorem aux9199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9199 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9199 (by decide)]
  rfl

theorem aux9201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9201 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9201 (by decide)]
  rfl

theorem aux9203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9203 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9203 (by decide)]
  rfl

theorem aux9205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9205 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9205 (by decide)]
  rfl

theorem aux9207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9207 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9207 (by decide)]
  rfl

theorem aux9209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9209 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9209 (by decide)]
  rfl

theorem aux9211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9211 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9211 (by decide)]
  rfl

theorem aux9213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9213 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9213 (by decide)]
  rfl

theorem aux9215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9215 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_21 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9215 (by decide)]
  rfl

theorem aux9409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9409 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9409 (by decide)]
  rfl

theorem aux9410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9410 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9410 (by decide)]
  rfl

theorem aux9411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9411 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9411 (by decide)]
  rfl

theorem aux9412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9412 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9412 (by decide)]
  rfl

theorem aux9413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9413 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9413 (by decide)]
  rfl

theorem aux9414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9414 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9414 (by decide)]
  rfl

theorem aux9415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9415 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9415 (by decide)]
  rfl

theorem aux9416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9416 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9416 (by decide)]
  rfl

theorem aux9417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9417 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9417 (by decide)]
  rfl

theorem aux9418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9418 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9418 (by decide)]
  rfl

theorem aux9419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9419 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9419 (by decide)]
  rfl

theorem aux9420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9420 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9420 (by decide)]
  rfl

theorem aux9421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9421 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9421 (by decide)]
  rfl

theorem aux9422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9422 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9422 (by decide)]
  rfl

theorem aux9423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9423 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9423 (by decide)]
  rfl

theorem aux9424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9424 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9424 (by decide)]
  rfl

theorem aux9425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9425 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9425 (by decide)]
  rfl

theorem aux9426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9426 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9426 (by decide)]
  rfl

theorem aux9427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9427 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9427 (by decide)]
  rfl

theorem aux9428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9428 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9428 (by decide)]
  rfl

theorem aux9429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9429 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9429 (by decide)]
  rfl

theorem aux9430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9430 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9430 (by decide)]
  rfl

theorem aux9431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9431 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9431 (by decide)]
  rfl

theorem aux9432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9432 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9432 (by decide)]
  rfl

theorem aux9433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9433 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9433 (by decide)]
  rfl

theorem aux9434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9434 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9434 (by decide)]
  rfl

theorem aux9435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9435 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9435 (by decide)]
  rfl

theorem aux9436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9436 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9436 (by decide)]
  rfl

theorem aux9437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9437 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9437 (by decide)]
  rfl

theorem aux9438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9438 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9438 (by decide)]
  rfl

theorem aux9439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9439 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9439 (by decide)]
  rfl

theorem aux9440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9440 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9440 (by decide)]
  rfl

theorem aux9441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9441 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9441 (by decide)]
  rfl

theorem aux9442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9442 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9442 (by decide)]
  rfl

theorem aux9443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9443 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9443 (by decide)]
  rfl

theorem aux9444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9444 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9444 (by decide)]
  rfl

theorem aux9445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9445 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9445 (by decide)]
  rfl

theorem aux9446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9446 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9446 (by decide)]
  rfl

theorem aux9447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9447 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9447 (by decide)]
  rfl

theorem aux9448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9448 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9448 (by decide)]
  rfl

theorem aux9449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9449 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9449 (by decide)]
  rfl

theorem aux9450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9450 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9450 (by decide)]
  rfl

theorem aux9451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9451 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9451 (by decide)]
  rfl

theorem aux9452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9452 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9452 (by decide)]
  rfl

theorem aux9453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9453 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9453 (by decide)]
  rfl

theorem aux9454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9454 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9454 (by decide)]
  rfl

theorem aux9455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9455 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9455 (by decide)]
  rfl

theorem aux9456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9456 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9456 (by decide)]
  rfl

theorem aux9457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9457 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9457 (by decide)]
  rfl

theorem aux9458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9458 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9458 (by decide)]
  rfl

theorem aux9459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9459 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9459 (by decide)]
  rfl

theorem aux9460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9460 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9460 (by decide)]
  rfl

theorem aux9461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9461 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9461 (by decide)]
  rfl

theorem aux9462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9462 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9462 (by decide)]
  rfl

theorem aux9463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9463 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9463 (by decide)]
  rfl

theorem aux9464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9464 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9464 (by decide)]
  rfl

theorem aux9465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9465 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9465 (by decide)]
  rfl

theorem aux9466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9466 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9466 (by decide)]
  rfl

theorem aux9467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9467 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9467 (by decide)]
  rfl

theorem aux9468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9468 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9468 (by decide)]
  rfl

theorem aux9469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9469 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9469 (by decide)]
  rfl

theorem aux9470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9470 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9470 (by decide)]
  rfl

theorem aux9471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9471 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9471 (by decide)]
  rfl

theorem aux9472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9472 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9472 (by decide)]
  rfl

theorem aux9473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9473 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9473 (by decide)]
  rfl

theorem aux9474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9474 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9474 (by decide)]
  rfl

theorem aux9475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9475 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9475 (by decide)]
  rfl

theorem aux9476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9476 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9476 (by decide)]
  rfl

theorem aux9477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9477 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9477 (by decide)]
  rfl

theorem aux9478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9478 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9478 (by decide)]
  rfl

theorem aux9479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9479 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9479 (by decide)]
  rfl

theorem aux9480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9480 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9480 (by decide)]
  rfl

theorem aux9481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9481 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9481 (by decide)]
  rfl

theorem aux9482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9482 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9482 (by decide)]
  rfl

theorem aux9483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9483 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9483 (by decide)]
  rfl

theorem aux9484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9484 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9484 (by decide)]
  rfl

theorem aux9485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9485 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9485 (by decide)]
  rfl

theorem aux9486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9486 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9486 (by decide)]
  rfl

theorem aux9487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9487 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9487 (by decide)]
  rfl

theorem aux9488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9488 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9488 (by decide)]
  rfl

theorem aux9489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9489 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9489 (by decide)]
  rfl

theorem aux9490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9490 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9490 (by decide)]
  rfl

theorem aux9491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9491 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9491 (by decide)]
  rfl

theorem aux9492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9492 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9492 (by decide)]
  rfl

theorem aux9493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9493 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9493 (by decide)]
  rfl

theorem aux9494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9494 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9494 (by decide)]
  rfl

theorem aux9495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9495 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9495 (by decide)]
  rfl

theorem aux9496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9496 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9496 (by decide)]
  rfl

theorem aux9497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9497 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9497 (by decide)]
  rfl

theorem aux9498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9498 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9498 (by decide)]
  rfl

theorem aux9499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9499 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9499 (by decide)]
  rfl

theorem aux9500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9500 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9500 (by decide)]
  rfl

theorem aux9501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9501 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9501 (by decide)]
  rfl

theorem aux9502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9502 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9502 (by decide)]
  rfl

theorem aux9503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9503 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9503 (by decide)]
  rfl

theorem aux9504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9504 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9504 (by decide)]
  rfl

theorem aux9505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9505 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9505 (by decide)]
  rfl

theorem aux9506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9506 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 4, 4]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 9506 (by decide)]
  rfl

theorem aux10315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10315 (by decide)]
  rfl

theorem aux10317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10317 (by decide)]
  rfl

theorem aux10319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10319 (by decide)]
  rfl

theorem aux10321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10321 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10321 (by decide)]
  rfl

theorem aux10323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10323 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10323 (by decide)]
  rfl

theorem aux10325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10325 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10325 (by decide)]
  rfl

theorem aux10327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10327 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10327 (by decide)]
  rfl

theorem aux10329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10329 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10329 (by decide)]
  rfl

theorem aux10331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10331 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10331 (by decide)]
  rfl

theorem aux10333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10333 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10333 (by decide)]
  rfl

theorem aux10335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10335 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10335 (by decide)]
  rfl

theorem aux10337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10337 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10337 (by decide)]
  rfl

theorem aux10339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10339 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10339 (by decide)]
  rfl

theorem aux10341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10341 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10341 (by decide)]
  rfl

theorem aux10343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10343 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10343 (by decide)]
  rfl

theorem aux10345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10345 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10345 (by decide)]
  rfl

theorem aux10347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10347 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10347 (by decide)]
  rfl

theorem aux10349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10349 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10349 (by decide)]
  rfl

theorem aux10351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10351 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10351 (by decide)]
  rfl

theorem aux10353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10353 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10353 (by decide)]
  rfl

theorem aux10355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10355 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10355 (by decide)]
  rfl

theorem aux10357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10357 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10357 (by decide)]
  rfl

theorem aux10359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10359 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10359 (by decide)]
  rfl

theorem aux10361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10361 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10361 (by decide)]
  rfl

theorem aux10363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10363 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10363 (by decide)]
  rfl

theorem aux10365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10365 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10365 (by decide)]
  rfl

theorem aux10367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10367 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10367 (by decide)]
  rfl

theorem aux10369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10369 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_22 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach114658.val Selector.valuation
  rw [Membership.selector 10369 (by decide)]
  rfl

end Section6Pilot.Assemble114658
