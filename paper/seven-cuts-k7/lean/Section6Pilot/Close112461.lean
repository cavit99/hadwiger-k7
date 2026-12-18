import Section6Pilot.Attach112461
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.PairedIndex
import Section6Pilot.Batch09
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble112461
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask112461 Attach112461 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def pair_0 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 1 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_1 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, true) | 2 => (2, true) | 3 => (2, false) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 1 | (2, false) => 3 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_2 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (1, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 2 | (2, false) => 1 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_3 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (2, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 3 | (2, false) => 1 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_4 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (0, true) | 2 => (2, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 3 | (2, false) => 0 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_5 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (0, true) | 2 => (1, true) | 3 => (2, true) | 4 => (2, false) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 1 | (1, false) => 0 | (1, true) => 2 | (2, false) => 4 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_6 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (2, false) | 2 => (1, true) | 3 => (2, true) | 4 => (0, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 4 | (1, false) => 0 | (1, true) => 2 | (2, false) => 1 | _ => 3
  left_inv := by decide
  right_inv := by decide

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 1095 then
    if k < 918 then
      if k < 754 then
        if k < 671 then
          match k with
          | 507 => ordFull t A {1,4,5} {2,3,6} 0 2
          | 508 => ordFull t B {1,4,5} {2,3,6} 0 2
          | 543 => Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 545 => Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 547 => Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 561 => Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 563 => Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 607 => Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 609 => Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 611 => Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 613 => Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | 619 => Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 621 => Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 633 => Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 635 => Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 637 => Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 639 => Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 643 => Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 645 => Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 655 => Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 657 => Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 659 => Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 661 => Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | 663 => Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 665 => Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 667 => Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 669 => Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | _ => False
        else
          match k with
          | 671 => Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 673 => Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 675 => Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 677 => Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | 731 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 732 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 733 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | 734 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
          | 735 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 736 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
          | 737 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 738 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 739 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 740 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
          | 741 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 742 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 743 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 744 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
          | 745 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 746 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 747 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 748 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 749 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 750 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | 751 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | 752 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | 753 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | _ => False
      else
        if k < 781 then
          match k with
          | 754 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 755 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 756 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 757 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 758 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
          | 759 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 760 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 761 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 762 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 763 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 764 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 765 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 766 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 767 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 768 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 769 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 770 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 771 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 772 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386)
          | 773 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 774 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 775 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 776 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 777 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 778 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | 779 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 780 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | _ => False
        else
          match k with
          | 781 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 782 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | 783 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 784 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 785 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 786 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | 897 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 898 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 899 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | 900 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
          | 901 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 902 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
          | 903 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 904 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 905 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 906 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
          | 907 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 908 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 909 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 910 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
          | 911 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 912 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 913 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 914 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 915 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 916 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | 917 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | _ => False
    else
      if k < 994 then
        if k < 945 then
          match k with
          | 918 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | 919 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 920 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 921 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 922 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 923 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 924 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
          | 925 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 926 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 927 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 928 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 929 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 930 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 931 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 932 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 933 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 934 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 935 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 936 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 937 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 938 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386)
          | 939 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 940 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 941 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 942 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 943 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 944 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | _ => False
        else
          match k with
          | 945 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 946 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 947 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 948 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | 949 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 950 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 951 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 952 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | 973 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 974 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 975 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
          | 976 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
          | 977 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 978 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 979 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 980 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 982 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
          | 984 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
          | 985 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 986 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 987 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 988 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 989 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2050) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2050)
          | 990 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2050) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2050)
          | 991 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 992 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 993 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | _ => False
      else
        if k < 1067 then
          match k with
          | 994 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 995 => Paired.Projects G t B (PairedIndex.edgeSet 526338)
          | 996 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526338)
          | 997 => Paired.Projects G t A (PairedIndex.edgeSet 526338)
          | 998 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526338)
          | 999 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 1000 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 1047 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 1048 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 1049 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | 1050 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
          | 1051 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 1052 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
          | 1053 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 1054 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 1055 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 1056 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
          | 1057 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 1058 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 1059 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 1060 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
          | 1061 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 1062 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 1063 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 1064 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 1065 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 1066 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | _ => False
        else
          match k with
          | 1067 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | 1068 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | 1069 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 1070 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 1071 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 1072 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 1073 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 1074 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
          | 1075 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 1076 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 1077 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 1078 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 1079 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 1080 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 1081 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 1082 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 1083 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 1084 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 1085 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 1086 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 1087 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 1088 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386)
          | 1089 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 1090 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 1091 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 1092 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 1093 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 1094 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | _ => False
  else
    if k < 5192 then
      if k < 3746 then
        if k < 3719 then
          match k with
          | 1095 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 1096 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 1097 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 1098 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | 1099 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 1100 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 1101 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 1102 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | 1124 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 1126 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128)
          | 1128 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 1130 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 1134 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704)
          | 1136 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | 1138 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 1140 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130)
          | 1142 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 1144 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 1147 => Paired.Projects G t A (PairedIndex.edgeSet 1048706)
          | 1148 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706)
          | 1150 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 3713 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 3714 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 3715 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 3716 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 3717 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | 3718 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
          | _ => False
        else
          match k with
          | 3719 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 3720 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 3721 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 3722 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
          | 3723 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 3724 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | 3725 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 3726 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 3727 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | 3728 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | 3729 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 3730 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
          | 3731 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 3732 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 3733 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 3734 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 3735 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 3736 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 3737 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 3738 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
          | 3739 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 3740 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
          | 3741 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 3742 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 3743 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 3744 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 3745 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | _ => False
      else
        if k < 5165 then
          match k with
          | 3746 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 3747 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 3748 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 3749 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 3750 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 3751 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 3752 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | 3753 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 3754 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 3755 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 3756 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 3757 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 3758 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 3759 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 3760 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | 3761 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 3762 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 3763 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 3764 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 3765 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 3766 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386)
          | 3767 => Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 3768 => Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | 5161 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 5162 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 5163 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 5164 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | _ => False
        else
          match k with
          | 5165 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | 5166 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
          | 5167 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 5168 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 5169 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 5170 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
          | 5171 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 5172 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 5173 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 5174 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 5175 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 5176 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 5177 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 5178 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
          | 5179 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 5180 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 5181 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 5182 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 5183 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 5184 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 5185 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 5186 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
          | 5187 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 5188 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386)
          | 5189 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 5190 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 5191 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | _ => False
    else
      if k < 13874 then
        if k < 5745 then
          match k with
          | 5192 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 5193 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 5194 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 5195 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 5196 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 5197 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 5198 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | 5199 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 5200 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | 5201 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | 5202 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | 5203 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 5204 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 5205 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 5206 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 5207 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 5208 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | 5209 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 5210 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 5211 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 5212 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 5213 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 5214 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
          | 5215 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 5216 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | 5741 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | 5743 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | _ => False
        else
          match k with
          | 5745 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 5747 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 5749 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 5751 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 5753 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 5755 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 5757 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 5759 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 5761 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 5763 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 5765 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 5767 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 5769 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 5771 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 5773 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 5775 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | 5777 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 5779 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 5781 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 5783 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 5785 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 5787 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 5789 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 5791 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 5793 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 5795 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 13873 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
          | _ => False
      else
        if k < 13901 then
          match k with
          | 13874 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
          | 13875 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
          | 13876 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
          | 13877 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2)
          | 13878 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2)
          | 13879 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18)
          | 13880 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18)
          | 13881 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
          | 13882 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
          | 13883 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
          | 13884 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
          | 13885 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866)
          | 13886 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866)
          | 13887 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882)
          | 13888 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882)
          | 13889 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
          | 13890 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
          | 13891 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
          | 13892 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
          | 13893 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962)
          | 13894 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962)
          | 13895 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978)
          | 13896 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978)
          | 13897 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
          | 13898 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
          | 13899 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
          | 13900 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
          | _ => False
        else
          match k with
          | 13901 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578)
          | 13902 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578)
          | 13903 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594)
          | 13904 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594)
          | 13905 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
          | 13906 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
          | 13907 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
          | 13908 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
          | 13909 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674)
          | 13910 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674)
          | 13911 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690)
          | 13912 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690)
          | 13913 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
          | 13914 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
          | 13915 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
          | 13916 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
          | 13917 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290)
          | 13918 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290)
          | 13919 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306)
          | 13920 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306)
          | 13921 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
          | 13922 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
          | 13923 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
          | 13924 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
          | 13925 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386)
          | 13926 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386)
          | 13927 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402)
          | 13928 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402)
          | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach112461.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 61) (hid : (if rev then 61 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 61 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112461.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 61) (hid : (if rev then 61 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 61 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112461.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 61) (hid : (if rev then 61 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 61 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112461.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 61)
    (hid : (if rev then 61 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 61 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach112461.val Selector.valuation
  rw [show (if rev then 61 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 61)
    (hid : (if rev then 61 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach112461.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (61 + k + 1) := by
  unfold v Attach112461.val Selector.valuation
  have hlen : 61 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 507 ↔ ordFull t A {1,4,5} {2,3,6} 0 2 := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 507 (by decide)]
  rfl

private theorem aux508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 508 ↔ ordFull t B {1,4,5} {2,3,6} 0 2 := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 508 (by decide)]
  rfl

private theorem aux543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 543 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 543 (by decide)]
  rfl

private theorem aux545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 545 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 545 (by decide)]
  rfl

private theorem aux547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 547 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 547 (by decide)]
  rfl

private theorem aux561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 561 ↔ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 561 (by decide)]
  rfl

private theorem aux563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 563 ↔ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 563 (by decide)]
  rfl

private theorem aux607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 607 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 607 (by decide)]
  rfl

private theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

private theorem aux611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 611 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 611 (by decide)]
  rfl

private theorem aux613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 613 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 613 (by decide)]
  rfl

private theorem aux619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 619 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 619 (by decide)]
  rfl

private theorem aux621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 621 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 621 (by decide)]
  rfl

private theorem aux633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 633 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 633 (by decide)]
  rfl

private theorem aux635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 635 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 635 (by decide)]
  rfl

private theorem aux637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 637 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 637 (by decide)]
  rfl

private theorem aux639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 639 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 639 (by decide)]
  rfl

private theorem aux643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 643 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 643 (by decide)]
  rfl

private theorem aux645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 645 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 645 (by decide)]
  rfl

private theorem aux655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 655 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 655 (by decide)]
  rfl

private theorem aux657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 657 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 657 (by decide)]
  rfl

private theorem aux659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 659 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 659 (by decide)]
  rfl

private theorem aux661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 661 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 661 (by decide)]
  rfl

private theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

private theorem aux665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 665 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 665 (by decide)]
  rfl

private theorem aux667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 667 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 667 (by decide)]
  rfl

private theorem aux669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 669 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 669 (by decide)]
  rfl

private theorem aux671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 671 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 671 (by decide)]
  rfl

private theorem aux673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 673 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 673 (by decide)]
  rfl

private theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

private theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

private theorem aux731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 731 (by decide)]
  rfl

private theorem aux732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 732 (by decide)]
  rfl

private theorem aux733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 733 (by decide)]
  rfl

private theorem aux734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 734 (by decide)]
  rfl

private theorem aux735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 735 (by decide)]
  rfl

private theorem aux736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 736 (by decide)]
  rfl

private theorem aux737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 737 (by decide)]
  rfl

private theorem aux738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 738 (by decide)]
  rfl

private theorem aux739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 739 (by decide)]
  rfl

private theorem aux740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 740 (by decide)]
  rfl

private theorem aux741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 741 (by decide)]
  rfl

private theorem aux742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 742 (by decide)]
  rfl

private theorem aux743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 743 (by decide)]
  rfl

private theorem aux744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 744 (by decide)]
  rfl

private theorem aux745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 745 (by decide)]
  rfl

private theorem aux746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 746 (by decide)]
  rfl

private theorem aux747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 747 (by decide)]
  rfl

private theorem aux748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 748 (by decide)]
  rfl

private theorem aux749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 749 (by decide)]
  rfl

private theorem aux750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 750 (by decide)]
  rfl

private theorem aux751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 751 (by decide)]
  rfl

private theorem aux752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 752 (by decide)]
  rfl

private theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

private theorem aux754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 754 (by decide)]
  rfl

private theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

private theorem aux756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 756 (by decide)]
  rfl

private theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

private theorem aux758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 758 (by decide)]
  rfl

private theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

private theorem aux760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 760 (by decide)]
  rfl

private theorem aux761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 761 (by decide)]
  rfl

private theorem aux762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 762 (by decide)]
  rfl

private theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

private theorem aux764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 764 (by decide)]
  rfl

private theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

private theorem aux766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 766 (by decide)]
  rfl

private theorem aux767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 767 (by decide)]
  rfl

private theorem aux768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 768 (by decide)]
  rfl

private theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

private theorem aux770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 770 (by decide)]
  rfl

private theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

private theorem aux772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 772 (by decide)]
  rfl

private theorem aux773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 773 (by decide)]
  rfl

private theorem aux774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 774 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 774 (by decide)]
  rfl

private theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

private theorem aux776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 776 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 776 (by decide)]
  rfl

private theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

private theorem aux778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 778 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 778 (by decide)]
  rfl

private theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

private theorem aux780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 780 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 780 (by decide)]
  rfl

private theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

private theorem aux782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 782 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 782 (by decide)]
  rfl

private theorem aux783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 783 (by decide)]
  rfl

private theorem aux784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 784 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 784 (by decide)]
  rfl

private theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

private theorem aux786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 786 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 786 (by decide)]
  rfl

private theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

private theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

private theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

private theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

private theorem aux909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 909 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 911 (by decide)]
  rfl

private theorem aux912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 912 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 912 (by decide)]
  rfl

private theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

private theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

private theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

private theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

private theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

private theorem aux920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 920 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 920 (by decide)]
  rfl

private theorem aux921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 921 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 921 (by decide)]
  rfl

private theorem aux922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 922 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 922 (by decide)]
  rfl

private theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

private theorem aux924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 924 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 924 (by decide)]
  rfl

private theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

private theorem aux931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 931 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 931 (by decide)]
  rfl

private theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

private theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

private theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 938 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 938 (by decide)]
  rfl

private theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

private theorem aux940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 940 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 940 (by decide)]
  rfl

private theorem aux941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 941 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 941 (by decide)]
  rfl

private theorem aux942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 942 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 942 (by decide)]
  rfl

private theorem aux943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 943 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 943 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

private theorem aux948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 948 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 948 (by decide)]
  rfl

private theorem aux949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 949 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 949 (by decide)]
  rfl

private theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

private theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

private theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

private theorem aux973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 973 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 973 (by decide)]
  rfl

private theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

private theorem aux975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 975 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 975 (by decide)]
  rfl

private theorem aux976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 976 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 976 (by decide)]
  rfl

private theorem aux977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 977 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 977 (by decide)]
  rfl

private theorem aux978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 978 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 978 (by decide)]
  rfl

private theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

private theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

private theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

private theorem aux984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 984 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 984 (by decide)]
  rfl

private theorem aux985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 985 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 985 (by decide)]
  rfl

private theorem aux986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 986 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 986 (by decide)]
  rfl

private theorem aux987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 987 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 987 (by decide)]
  rfl

private theorem aux988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 988 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 988 (by decide)]
  rfl

private theorem aux989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 989 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2050) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2050) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 989 (by decide)]
  rfl

private theorem aux990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 990 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 2050) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2050) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 990 (by decide)]
  rfl

private theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

private theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

private theorem aux993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 993 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 993 (by decide)]
  rfl

private theorem aux994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 994 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 994 (by decide)]
  rfl

private theorem aux995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 995 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526338) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 995 (by decide)]
  rfl

private theorem aux996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 996 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526338) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 996 (by decide)]
  rfl

private theorem aux997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 997 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526338) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 997 (by decide)]
  rfl

private theorem aux998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 998 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 526338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526338) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 998 (by decide)]
  rfl

private theorem aux999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 999 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 999 (by decide)]
  rfl

private theorem aux1000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1000 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1000 (by decide)]
  rfl

private theorem aux1047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1047 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1047 (by decide)]
  rfl

private theorem aux1048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1048 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1048 (by decide)]
  rfl

private theorem aux1049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1049 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1049 (by decide)]
  rfl

private theorem aux1050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1050 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1050 (by decide)]
  rfl

private theorem aux1051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1051 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1051 (by decide)]
  rfl

private theorem aux1052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1052 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1052 (by decide)]
  rfl

private theorem aux1053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1053 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1053 (by decide)]
  rfl

private theorem aux1054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1054 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1054 (by decide)]
  rfl

private theorem aux1055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1055 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1055 (by decide)]
  rfl

private theorem aux1056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1056 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1056 (by decide)]
  rfl

private theorem aux1057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1057 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1057 (by decide)]
  rfl

private theorem aux1058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1058 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1058 (by decide)]
  rfl

private theorem aux1059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1059 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1059 (by decide)]
  rfl

private theorem aux1060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1060 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1060 (by decide)]
  rfl

private theorem aux1061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1061 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1061 (by decide)]
  rfl

private theorem aux1062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1062 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1062 (by decide)]
  rfl

private theorem aux1063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1063 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1063 (by decide)]
  rfl

private theorem aux1064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1064 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1064 (by decide)]
  rfl

private theorem aux1065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1065 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1065 (by decide)]
  rfl

private theorem aux1066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1066 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1066 (by decide)]
  rfl

private theorem aux1067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1067 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1067 (by decide)]
  rfl

private theorem aux1068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1068 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1068 (by decide)]
  rfl

private theorem aux1069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1069 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1069 (by decide)]
  rfl

private theorem aux1070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1070 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1070 (by decide)]
  rfl

private theorem aux1071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1071 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1071 (by decide)]
  rfl

private theorem aux1072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1072 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1072 (by decide)]
  rfl

private theorem aux1073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1073 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1073 (by decide)]
  rfl

private theorem aux1074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1074 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1074 (by decide)]
  rfl

private theorem aux1075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1075 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1075 (by decide)]
  rfl

private theorem aux1076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1076 (by decide)]
  rfl

private theorem aux1077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1077 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1077 (by decide)]
  rfl

private theorem aux1078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1078 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1078 (by decide)]
  rfl

private theorem aux1079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1079 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1079 (by decide)]
  rfl

private theorem aux1080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1080 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1080 (by decide)]
  rfl

private theorem aux1081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1081 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1081 (by decide)]
  rfl

private theorem aux1082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1082 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1082 (by decide)]
  rfl

private theorem aux1083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1083 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1083 (by decide)]
  rfl

private theorem aux1084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1084 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1084 (by decide)]
  rfl

private theorem aux1085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1085 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1085 (by decide)]
  rfl

private theorem aux1086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1086 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1086 (by decide)]
  rfl

private theorem aux1087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1087 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1087 (by decide)]
  rfl

private theorem aux1088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1088 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1088 (by decide)]
  rfl

private theorem aux1089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1089 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1089 (by decide)]
  rfl

private theorem aux1090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1090 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1090 (by decide)]
  rfl

private theorem aux1091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1091 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1091 (by decide)]
  rfl

private theorem aux1092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1092 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1092 (by decide)]
  rfl

private theorem aux1093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1093 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1093 (by decide)]
  rfl

private theorem aux1094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1094 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1094 (by decide)]
  rfl

private theorem aux1095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1095 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1095 (by decide)]
  rfl

private theorem aux1096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1096 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1096 (by decide)]
  rfl

private theorem aux1097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1097 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1097 (by decide)]
  rfl

private theorem aux1098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1098 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1098 (by decide)]
  rfl

private theorem aux1099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1099 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1099 (by decide)]
  rfl

private theorem aux1100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1100 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1100 (by decide)]
  rfl

private theorem aux1101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1101 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1101 (by decide)]
  rfl

private theorem aux1102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1102 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1102 (by decide)]
  rfl

private theorem aux1124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1124 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1124 (by decide)]
  rfl

private theorem aux1126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1126 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1126 (by decide)]
  rfl

private theorem aux1128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1128 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1128 (by decide)]
  rfl

private theorem aux1130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1130 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1130 (by decide)]
  rfl

private theorem aux1134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1134 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1134 (by decide)]
  rfl

private theorem aux1136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1136 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1136 (by decide)]
  rfl

private theorem aux1138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1138 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1138 (by decide)]
  rfl

private theorem aux1140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1140 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1140 (by decide)]
  rfl

private theorem aux1142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1142 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1142 (by decide)]
  rfl

private theorem aux1144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1144 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1144 (by decide)]
  rfl

private theorem aux1147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1147 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1147 (by decide)]
  rfl

private theorem aux1148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1148 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1148 (by decide)]
  rfl

private theorem aux1150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1150 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 1150 (by decide)]
  rfl

private theorem aux3713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3713 (by decide)]
  rfl

private theorem aux3714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3714 (by decide)]
  rfl

private theorem aux3715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3715 (by decide)]
  rfl

private theorem aux3716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3716 (by decide)]
  rfl

private theorem aux3717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3717 (by decide)]
  rfl

private theorem aux3718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3718 (by decide)]
  rfl

private theorem aux3719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3719 (by decide)]
  rfl

private theorem aux3720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3720 (by decide)]
  rfl

private theorem aux3721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3721 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3721 (by decide)]
  rfl

private theorem aux3722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3722 (by decide)]
  rfl

private theorem aux3723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3723 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3723 (by decide)]
  rfl

private theorem aux3724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3724 (by decide)]
  rfl

private theorem aux3725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3725 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3725 (by decide)]
  rfl

private theorem aux3726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3726 (by decide)]
  rfl

private theorem aux3727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3727 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3727 (by decide)]
  rfl

private theorem aux3728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3728 (by decide)]
  rfl

private theorem aux3729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3729 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3729 (by decide)]
  rfl

private theorem aux3730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3730 (by decide)]
  rfl

private theorem aux3731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3731 (by decide)]
  rfl

private theorem aux3732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3732 (by decide)]
  rfl

private theorem aux3733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3733 (by decide)]
  rfl

private theorem aux3734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3734 (by decide)]
  rfl

private theorem aux3735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3735 (by decide)]
  rfl

private theorem aux3736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3736 (by decide)]
  rfl

private theorem aux3737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3737 (by decide)]
  rfl

private theorem aux3738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3738 (by decide)]
  rfl

private theorem aux3739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3739 (by decide)]
  rfl

private theorem aux3740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3740 (by decide)]
  rfl

private theorem aux3741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3741 (by decide)]
  rfl

private theorem aux3742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3742 (by decide)]
  rfl

private theorem aux3743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3743 (by decide)]
  rfl

private theorem aux3744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3744 (by decide)]
  rfl

private theorem aux3745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3745 (by decide)]
  rfl

private theorem aux3746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3746 (by decide)]
  rfl

private theorem aux3747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3747 (by decide)]
  rfl

private theorem aux3748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3748 (by decide)]
  rfl

private theorem aux3749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3749 (by decide)]
  rfl

private theorem aux3750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3750 (by decide)]
  rfl

private theorem aux3751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3751 (by decide)]
  rfl

private theorem aux3752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3752 (by decide)]
  rfl

private theorem aux3753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3753 (by decide)]
  rfl

private theorem aux3754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3754 (by decide)]
  rfl

private theorem aux3755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3755 (by decide)]
  rfl

private theorem aux3756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3756 (by decide)]
  rfl

private theorem aux3757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3757 (by decide)]
  rfl

private theorem aux3758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3758 (by decide)]
  rfl

private theorem aux3759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3759 (by decide)]
  rfl

private theorem aux3760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3760 (by decide)]
  rfl

private theorem aux3761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3761 (by decide)]
  rfl

private theorem aux3762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3762 (by decide)]
  rfl

private theorem aux3763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3763 (by decide)]
  rfl

private theorem aux3764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3764 (by decide)]
  rfl

private theorem aux3765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3765 (by decide)]
  rfl

private theorem aux3766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3766 (by decide)]
  rfl

private theorem aux3767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3767 (by decide)]
  rfl

private theorem aux3768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 3768 (by decide)]
  rfl

private theorem aux5161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5161 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5161 (by decide)]
  rfl

private theorem aux5162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5162 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5162 (by decide)]
  rfl

private theorem aux5163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5163 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5163 (by decide)]
  rfl

private theorem aux5164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5164 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5164 (by decide)]
  rfl

private theorem aux5165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5165 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5165 (by decide)]
  rfl

private theorem aux5166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5166 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5166 (by decide)]
  rfl

private theorem aux5167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5167 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5167 (by decide)]
  rfl

private theorem aux5168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5168 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5168 (by decide)]
  rfl

private theorem aux5169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5169 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5169 (by decide)]
  rfl

private theorem aux5170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5170 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5170 (by decide)]
  rfl

private theorem aux5171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5171 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5171 (by decide)]
  rfl

private theorem aux5172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5172 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5172 (by decide)]
  rfl

private theorem aux5173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5173 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5173 (by decide)]
  rfl

private theorem aux5174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5174 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5174 (by decide)]
  rfl

private theorem aux5175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5175 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5175 (by decide)]
  rfl

private theorem aux5176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5176 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5176 (by decide)]
  rfl

private theorem aux5177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5177 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5177 (by decide)]
  rfl

private theorem aux5178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5178 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5178 (by decide)]
  rfl

private theorem aux5179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5179 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5179 (by decide)]
  rfl

private theorem aux5180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5180 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5180 (by decide)]
  rfl

private theorem aux5181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5181 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5181 (by decide)]
  rfl

private theorem aux5182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5182 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5182 (by decide)]
  rfl

private theorem aux5183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5183 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5183 (by decide)]
  rfl

private theorem aux5184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5184 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5184 (by decide)]
  rfl

private theorem aux5185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5185 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5185 (by decide)]
  rfl

private theorem aux5186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5186 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5186 (by decide)]
  rfl

private theorem aux5187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5187 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5187 (by decide)]
  rfl

private theorem aux5188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5188 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5188 (by decide)]
  rfl

private theorem aux5189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5189 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5189 (by decide)]
  rfl

private theorem aux5190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5190 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5190 (by decide)]
  rfl

private theorem aux5191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5191 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5191 (by decide)]
  rfl

private theorem aux5192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5192 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5192 (by decide)]
  rfl

private theorem aux5193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5193 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5193 (by decide)]
  rfl

private theorem aux5194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5194 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5194 (by decide)]
  rfl

private theorem aux5195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5195 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5195 (by decide)]
  rfl

private theorem aux5196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5196 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5196 (by decide)]
  rfl

private theorem aux5197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5197 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5197 (by decide)]
  rfl

private theorem aux5198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5198 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5198 (by decide)]
  rfl

private theorem aux5199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5199 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5199 (by decide)]
  rfl

private theorem aux5200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5200 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5200 (by decide)]
  rfl

private theorem aux5201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5201 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5201 (by decide)]
  rfl

private theorem aux5202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5202 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5202 (by decide)]
  rfl

private theorem aux5203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5203 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5203 (by decide)]
  rfl

private theorem aux5204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5204 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5204 (by decide)]
  rfl

private theorem aux5205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5205 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5205 (by decide)]
  rfl

private theorem aux5206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5206 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5206 (by decide)]
  rfl

private theorem aux5207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5207 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5207 (by decide)]
  rfl

private theorem aux5208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5208 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5208 (by decide)]
  rfl

private theorem aux5209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5209 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5209 (by decide)]
  rfl

private theorem aux5210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5210 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5210 (by decide)]
  rfl

private theorem aux5211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5211 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5211 (by decide)]
  rfl

private theorem aux5212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5212 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5212 (by decide)]
  rfl

private theorem aux5213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5213 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5213 (by decide)]
  rfl

private theorem aux5214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5214 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5214 (by decide)]
  rfl

private theorem aux5215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5215 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5215 (by decide)]
  rfl

private theorem aux5216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5216 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5216 (by decide)]
  rfl

private theorem aux5741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5741 (by decide)]
  rfl

private theorem aux5743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5743 (by decide)]
  rfl

private theorem aux5745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5745 (by decide)]
  rfl

private theorem aux5747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5747 (by decide)]
  rfl

private theorem aux5749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5749 (by decide)]
  rfl

private theorem aux5751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5751 (by decide)]
  rfl

private theorem aux5753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5753 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5753 (by decide)]
  rfl

private theorem aux5755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5755 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5755 (by decide)]
  rfl

private theorem aux5757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5757 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5757 (by decide)]
  rfl

private theorem aux5759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5759 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5759 (by decide)]
  rfl

private theorem aux5761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5761 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5761 (by decide)]
  rfl

private theorem aux5763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5763 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5763 (by decide)]
  rfl

private theorem aux5765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5765 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5765 (by decide)]
  rfl

private theorem aux5767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5767 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5767 (by decide)]
  rfl

private theorem aux5769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5769 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5769 (by decide)]
  rfl

private theorem aux5771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5771 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5771 (by decide)]
  rfl

private theorem aux5773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5773 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5773 (by decide)]
  rfl

private theorem aux5775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5775 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5775 (by decide)]
  rfl

private theorem aux5777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5777 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5777 (by decide)]
  rfl

private theorem aux5779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5779 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5779 (by decide)]
  rfl

private theorem aux5781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5781 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5781 (by decide)]
  rfl

private theorem aux5783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5783 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5783 (by decide)]
  rfl

private theorem aux5785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5785 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5785 (by decide)]
  rfl

private theorem aux5787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5787 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5787 (by decide)]
  rfl

private theorem aux5789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5789 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5789 (by decide)]
  rfl

private theorem aux5791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5791 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5791 (by decide)]
  rfl

private theorem aux5793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5793 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5793 (by decide)]
  rfl

private theorem aux5795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5795 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 5795 (by decide)]
  rfl

private theorem aux13873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13873 (by decide)]
  rfl

private theorem aux13874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13874 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13874 (by decide)]
  rfl

private theorem aux13875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13875 (by decide)]
  rfl

private theorem aux13876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13876 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13876 (by decide)]
  rfl

private theorem aux13877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13877 (by decide)]
  rfl

private theorem aux13878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13878 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13878 (by decide)]
  rfl

private theorem aux13879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13879 (by decide)]
  rfl

private theorem aux13880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13880 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13880 (by decide)]
  rfl

private theorem aux13881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13881 (by decide)]
  rfl

private theorem aux13882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13882 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13882 (by decide)]
  rfl

private theorem aux13883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13883 (by decide)]
  rfl

private theorem aux13884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13884 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13884 (by decide)]
  rfl

private theorem aux13885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13885 (by decide)]
  rfl

private theorem aux13886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13886 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13886 (by decide)]
  rfl

private theorem aux13887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13887 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13887 (by decide)]
  rfl

private theorem aux13888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13888 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13888 (by decide)]
  rfl

private theorem aux13889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13889 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13889 (by decide)]
  rfl

private theorem aux13890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13890 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13890 (by decide)]
  rfl

private theorem aux13891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13891 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13891 (by decide)]
  rfl

private theorem aux13892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13892 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13892 (by decide)]
  rfl

private theorem aux13893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13893 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13893 (by decide)]
  rfl

private theorem aux13894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13894 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13894 (by decide)]
  rfl

private theorem aux13895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13895 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13895 (by decide)]
  rfl

private theorem aux13896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13896 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13896 (by decide)]
  rfl

private theorem aux13897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13897 (by decide)]
  rfl

private theorem aux13898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13898 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13898 (by decide)]
  rfl

private theorem aux13899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13899 (by decide)]
  rfl

private theorem aux13900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13900 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13900 (by decide)]
  rfl

private theorem aux13901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13901 (by decide)]
  rfl

private theorem aux13902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13902 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13902 (by decide)]
  rfl

private theorem aux13903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13903 (by decide)]
  rfl

private theorem aux13904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13904 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13904 (by decide)]
  rfl

private theorem aux13905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13905 (by decide)]
  rfl

private theorem aux13906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13906 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13906 (by decide)]
  rfl

private theorem aux13907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13907 (by decide)]
  rfl

private theorem aux13908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13908 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13908 (by decide)]
  rfl

private theorem aux13909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13909 (by decide)]
  rfl

private theorem aux13910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13910 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13910 (by decide)]
  rfl

private theorem aux13911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13911 (by decide)]
  rfl

private theorem aux13912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13912 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13912 (by decide)]
  rfl

private theorem aux13913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13913 (by decide)]
  rfl

private theorem aux13914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13914 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13914 (by decide)]
  rfl

private theorem aux13915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13915 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13915 (by decide)]
  rfl

private theorem aux13916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13916 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13916 (by decide)]
  rfl

private theorem aux13917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13917 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13917 (by decide)]
  rfl

private theorem aux13918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13918 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13918 (by decide)]
  rfl

private theorem aux13919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13919 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13919 (by decide)]
  rfl

private theorem aux13920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13920 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13920 (by decide)]
  rfl

private theorem aux13921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13921 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13921 (by decide)]
  rfl

private theorem aux13922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13922 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13922 (by decide)]
  rfl

private theorem aux13923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13923 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13923 (by decide)]
  rfl

private theorem aux13924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13924 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13924 (by decide)]
  rfl

private theorem aux13925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13925 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13925 (by decide)]
  rfl

private theorem aux13926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13926 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13926 (by decide)]
  rfl

private theorem aux13927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13927 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13927 (by decide)]
  rfl

private theorem aux13928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13928 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach112461.val Selector.valuation
  rw [Membership.selector 13928 (by decide)]
  rfl

private theorem c20 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : ¬ v t A B 1 → ¬ v t A B 15 → ¬ v t A B 22 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  have st : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, Census.bit 112461 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.hasBlockRaw 112) (fun p => Joint.decode 112 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [1, 15, 22, 37, 56] (by decide +kernel)
    (Family.exact_block t h.crit h.sep h.cut h.ha h.hb (Joint.decode 112) (by decide) st)

private theorem c41 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : ¬ v t A B 62 → ¬ v t A B 76 → ¬ v t A B 83 → ¬ v t A B 98 → ¬ v t A B 117 → False := by
  have st : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, Census.bit 112461 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 61) h.agree checked matched outB
    (RawIndex.hasBlockRaw 112) (fun p => Joint.decode 112 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [62, 76, 83, 98, 117] (by decide +kernel)
    (Family.exact_block t h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb (Joint.decode 112) (by decide) st)

private theorem c169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 15 → ¬ v t A B 56 → ¬ v t A B 19 → ¬ v t A B 16 → ¬ v t A B 18 → ¬ v t A B 62 → ¬ v t A B 76 → False := by
  intro hp
  unfold v Attach112461.val Selector.valuation at hp
  have hm : ps[14] ∈ family G t A := (Membership.left 14 (by decide)).mp hp
  have hsub : ∀ s ∈ ([5, 112] : List Nat), Joint.decode s ∈ ps[14] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([5, 112] : List Nat), s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 14 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[14].card = raw[14].length := by
    have hok := matched.2 14 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([5, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[14].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := 61) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [5, 112] hsub hbud [56, 19, 16, 18, 62, 76]
    (by decide +kernel) (by decide +kernel)

private theorem c170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 76 → ¬ v t A B 117 → ¬ v t A B 80 → ¬ v t A B 77 → ¬ v t A B 79 → ¬ v t A B 1 → ¬ v t A B 15 → False := by
  intro hp
  unfold v Attach112461.val Selector.valuation at hp
  have hm : ps[14] ∈ family G t B := (Membership.right 14 (by decide)).mp hp
  have hsub : ∀ s ∈ ([5, 112] : List Nat), Joint.decode s ∈ ps[14] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([5, 112] : List Nat), s ∈ raw[14] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 14 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[14].card = raw[14].length := by
    have hok := matched.2 14 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([5, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[14].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 61) (offY := 0) h.agree checked matched h.crit
    h.flip.sep h.flip.cut h.flip.ha h.flip.hb outB outA (by decide) (by decide) hm [5, 112] hsub hbud [117, 80, 77, 79, 1, 15]
    (by decide +kernel) (by decide +kernel)

private theorem c193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 22 → ¬ v t A B 56 → ¬ v t A B 26 → ¬ v t A B 23 → ¬ v t A B 25 → ¬ v t A B 62 → ¬ v t A B 83 → False := by
  intro hp
  unfold v Attach112461.val Selector.valuation at hp
  have hm : ps[21] ∈ family G t A := (Membership.left 21 (by decide)).mp hp
  have hsub : ∀ s ∈ ([10, 112] : List Nat), Joint.decode s ∈ ps[21] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[21] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([10, 112] : List Nat), s ∈ raw[21] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 21 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[21].card = raw[21].length := by
    have hok := matched.2 21 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([10, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[21].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 0) (offY := 61) h.agree checked matched h.crit
    h.sep h.cut h.ha h.hb outA outB (by decide) (by decide) hm [10, 112] hsub hbud [56, 26, 23, 25, 62, 83]
    (by decide +kernel) (by decide +kernel)

private theorem c194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 83 → ¬ v t A B 117 → ¬ v t A B 87 → ¬ v t A B 84 → ¬ v t A B 86 → ¬ v t A B 1 → ¬ v t A B 22 → False := by
  intro hp
  unfold v Attach112461.val Selector.valuation at hp
  have hm : ps[21] ∈ family G t B := (Membership.right 21 (by decide)).mp hp
  have hsub : ∀ s ∈ ([10, 112] : List Nat), Joint.decode s ∈ ps[21] ∧ 2 ≤ (Joint.decode s).card := by
    intro s hs
    have hmem : s ∈ raw[21] ∧ 2 ≤ (Joint.decode s).card :=
      (by decide +kernel : ∀ s ∈ ([10, 112] : List Nat), s ∈ raw[21] ∧ 2 ≤ (Joint.decode s).card) s hs
    exact ⟨(RawIndex.mem_of_ok (matched.2 21 (by decide) (by decide)) _).mpr ⟨s, hmem.1, rfl⟩, hmem.2⟩
  have hcard : ps[21].card = raw[21].length := by
    have hok := matched.2 21 (by decide) (by decide)
    rw [← hok.2, List.toFinset_card_of_nodup hok.1]
    simp [SlotCheck.parts]
  have hbud : (([10, 112] : List Nat).map Joint.decode).toFinset.card ≤ 6 - ps[21].card := by
    rw [hcard]; decide +kernel
  exact RawIndex.spare_raw (offX := 61) (offY := 0) h.agree checked matched h.crit
    h.flip.sep h.flip.cut h.flip.ha h.flip.hb outB outA (by decide) (by decide) hm [10, 112] hsub hbud [117, 87, 84, 86, 1, 22]
    (by decide +kernel) (by decide +kernel)

private theorem c13511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1 → ¬ v t A B 15 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1 → ¬ v t A B 56 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,2,1,3⟩) h (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 62 → ¬ v t A B 83 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 62 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 62 → ¬ v t A B 117 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 6 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,3,6⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 67 → ¬ v t A B 105 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 43 105 [0, 1, 2, 3, 1, 1, 3] (TradeIndex.face ⟨0,2,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,3,6⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 5 67 [0, 1, 0, 2, 1, 1, 2] (TradeIndex.face ⟨0,2,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c13523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 507 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := (aux507.mp p).1
  rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 28 → ¬ v t A B 507 → ¬ v t A B 44 → False := by
  intro p na507 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 27 28 (by decide) rfl [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112461 0 j = true → ∃ u ∈ ({2,3,6} : Finset V).erase j, Census.bit 112461 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112461 0 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na507 (aux507.mpr hand)

private theorem c13534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 508 → ¬ v t A B 105 → False := by
  intro p deny
  have mem := (aux508.mp p).1
  rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 105 (by decide) rfl [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c13542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 89 → ¬ v t A B 508 → ¬ v t A B 105 → False := by
  intro p na508 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,5} {2,3,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 27 89 (by decide) rfl [0, 1, 2, 2, 1, 1, 2] rfl {1,4,5} {2,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({2,3,6} : Finset V).erase 2 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 43 105 (by decide) rfl [0, 1, 2, 3, 1, 1, 3] rfl {1,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112461 0 j = true → ∃ u ∈ ({2,3,6} : Finset V).erase j, Census.bit 112461 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,3,6} : Finset V), Census.bit 112461 0 j ≠ true → j = 2 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na508 (aux508.mpr hand)

private theorem c13546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 28 → ¬ v t A B 33 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 27 28 (by decide) rfl [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112461 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112461 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112461 0 j = true) j hj)

private theorem c13549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 89 → ¬ v t A B 94 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 27 89 (by decide) rfl [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,5} : Finset V).erase 4 = {1,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 32 94 (by decide) rfl [0, 1, 2, 2, 3, 1, 2] rfl {2,3,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112461 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112461 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112461 0 j = true) j hj)

private theorem c13550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 89 → ¬ v t A B 91 → False := by
  intro p deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,3,6} {1,4,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 27 89 (by decide) rfl [0, 1, 2, 2, 1, 1, 2] rfl {2,3,6} {1,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({1,4,5} : Finset V).erase 5 = {1,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 29 91 (by decide) rfl [0, 1, 2, 2, 1, 3, 2] rfl {2,3,6} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112461 0 j = true → ∃ u ∈ ({1,4,5} : Finset V).erase j, Census.bit 112461 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · exact nonadj ((by decide +kernel : ∀ j ∈ ({1,4,5} : Finset V), Census.bit 112461 0 j = true) j hj)

private theorem c13623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 543 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 9 → ¬ v t A B 15 → ¬ v t A B 19 → False := by
  intro p
  have hpr := (aux543.mp p) (PairedIndex.edgeSet 1048578)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048578 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048578 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1048578) (PairedIndex.edgeSet 1048578) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 4, 9, 15, 19] (by decide +kernel) hpr

private theorem c13628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 545 → ¬ v t A B 62 → ¬ v t A B 64 → ¬ v t A B 73 → ¬ v t A B 76 → ¬ v t A B 79 → False := by
  intro p
  have hpr := (aux545.mp p) (PairedIndex.edgeSet 524290)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524290 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524290 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 524290) (PairedIndex.edgeSet 524290) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 64, 73, 76, 79] (by decide +kernel) hpr

private theorem c13633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 547 → ¬ v t A B 1 → ¬ v t A B 3 → ¬ v t A B 12 → ¬ v t A B 15 → ¬ v t A B 18 → False := by
  intro p
  have hpr := (aux547.mp p) (PairedIndex.edgeSet 524290)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524290 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524290 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 524290) (PairedIndex.edgeSet 524290) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 3, 12, 15, 18] (by decide +kernel) hpr

private theorem c13668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 561 → ¬ v t A B 62 → ¬ v t A B 63 → ¬ v t A B 64 → ¬ v t A B 65 → ¬ v t A B 66 → False := by
  intro p
  have hpr := (aux561.mp p) (PairedIndex.edgeSet 18)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 18 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 18 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 18) (PairedIndex.edgeSet 18) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 63, 64, 65, 66] (by decide +kernel) hpr

private theorem c13673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 563 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → ¬ v t A B 4 → ¬ v t A B 5 → False := by
  intro p
  have hpr := (aux563.mp p) (PairedIndex.edgeSet 18)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 18 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 18 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 18) (PairedIndex.edgeSet 18) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 2, 3, 4, 5] (by decide +kernel) hpr

private theorem c13864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 607 → ¬ v t A B 62 → ¬ v t A B 83 → False := by
  intro p
  have hpr := (aux607.mp p) (PairedIndex.edgeSet 1572880)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572880 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1572880 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572880) (PairedIndex.edgeSet 1572880) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 83] (by decide +kernel) hpr

private theorem c13874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 609 → ¬ v t A B 1 → ¬ v t A B 22 → False := by
  intro p
  have hpr := (aux609.mp p) (PairedIndex.edgeSet 1572880)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572880 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572880 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572880) (PairedIndex.edgeSet 1572880) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 22] (by decide +kernel) hpr

private theorem c13876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 609 → ¬ v t A B 4 → ¬ v t A B 26 → False := by
  intro p
  have hpr := (aux609.mp p) (PairedIndex.edgeSet 1048592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048592 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572880) (PairedIndex.edgeSet 1048592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [4, 26] (by decide +kernel) hpr

private theorem c13878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 609 → ¬ v t A B 3 → ¬ v t A B 25 → False := by
  intro p
  have hpr := (aux609.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524304 1048576)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572880) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [3, 25] (by decide +kernel) hpr

private theorem c13884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 611 → ¬ v t A B 62 → ¬ v t A B 83 → False := by
  intro p
  have hpr := (aux611.mp p) (PairedIndex.edgeSet 1064976)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064976 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1064976 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064976) (PairedIndex.edgeSet 1064976) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 83] (by decide +kernel) hpr

private theorem c13894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 613 → ¬ v t A B 1 → ¬ v t A B 22 → False := by
  intro p
  have hpr := (aux613.mp p) (PairedIndex.edgeSet 1064976)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064976 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064976 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064976) (PairedIndex.edgeSet 1064976) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 22] (by decide +kernel) hpr

private theorem c13896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 613 → ¬ v t A B 4 → ¬ v t A B 26 → False := by
  intro p
  have hpr := (aux613.mp p) (PairedIndex.edgeSet 1048592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048592 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064976) (PairedIndex.edgeSet 1048592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [4, 26] (by decide +kernel) hpr

private theorem c13920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 619 → ¬ v t A B 62 → ¬ v t A B 83 → False := by
  intro p
  have hpr := (aux619.mp p) (PairedIndex.edgeSet 540688)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540688 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 540688 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540688) (PairedIndex.edgeSet 540688) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 83] (by decide +kernel) hpr

private theorem c13930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 621 → ¬ v t A B 1 → ¬ v t A B 22 → False := by
  intro p
  have hpr := (aux621.mp p) (PairedIndex.edgeSet 540688)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540688 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540688 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540688) (PairedIndex.edgeSet 540688) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 22] (by decide +kernel) hpr

private theorem c13932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 621 → ¬ v t A B 3 → ¬ v t A B 25 → False := by
  intro p
  have hpr := (aux621.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524304 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540688) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [3, 25] (by decide +kernel) hpr

private theorem c13988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 633 → ¬ v t A B 62 → ¬ v t A B 76 → False := by
  intro p
  have hpr := (aux633.mp p) (PairedIndex.edgeSet 1572866)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572866 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1572866 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572866) (PairedIndex.edgeSet 1572866) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 76] (by decide +kernel) hpr

private theorem c13989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 633 → ¬ v t A B 83 → ¬ v t A B 98 → ¬ v t A B 117 → False := by
  intro p
  have hpr := (aux633.mp p) (PairedIndex.edgeSet 1572864)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572864 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1572864 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572866) (PairedIndex.edgeSet 1572864) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83, 98, 117] (by decide +kernel) hpr

private theorem c13998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 635 → ¬ v t A B 1 → ¬ v t A B 15 → False := by
  intro p
  have hpr := (aux635.mp p) (PairedIndex.edgeSet 1572866)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572866 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572866 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572866) (PairedIndex.edgeSet 1572866) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 15] (by decide +kernel) hpr

private theorem c13999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 635 → ¬ v t A B 22 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  intro p
  have hpr := (aux635.mp p) (PairedIndex.edgeSet 1572864)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572864 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572864 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572866) (PairedIndex.edgeSet 1572864) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22, 37, 56] (by decide +kernel) hpr

private theorem c14008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 637 → ¬ v t A B 62 → ¬ v t A B 76 → False := by
  intro p
  have hpr := (aux637.mp p) (PairedIndex.edgeSet 1064962)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064962 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1064962 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064962) (PairedIndex.edgeSet 1064962) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 76] (by decide +kernel) hpr

private theorem c14009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 637 → ¬ v t A B 83 → ¬ v t A B 98 → ¬ v t A B 117 → False := by
  intro p
  have hpr := (aux637.mp p) (PairedIndex.edgeSet 1064960)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064960 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1064960 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064962) (PairedIndex.edgeSet 1064960) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83, 98, 117] (by decide +kernel) hpr

private theorem c14018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 639 → ¬ v t A B 1 → ¬ v t A B 15 → False := by
  intro p
  have hpr := (aux639.mp p) (PairedIndex.edgeSet 1064962)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064962 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064962 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064962) (PairedIndex.edgeSet 1064962) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 15] (by decide +kernel) hpr

private theorem c14019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 639 → ¬ v t A B 22 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  intro p
  have hpr := (aux639.mp p) (PairedIndex.edgeSet 1064960)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064960 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064960 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064962) (PairedIndex.edgeSet 1064960) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22, 37, 56] (by decide +kernel) hpr

private theorem c14036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 643 → ¬ v t A B 62 → ¬ v t A B 76 → False := by
  intro p
  have hpr := (aux643.mp p) (PairedIndex.edgeSet 540674)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540674 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 540674 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540674) (PairedIndex.edgeSet 540674) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 76] (by decide +kernel) hpr

private theorem c14037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 643 → ¬ v t A B 83 → ¬ v t A B 98 → ¬ v t A B 117 → False := by
  intro p
  have hpr := (aux643.mp p) (PairedIndex.edgeSet 540672)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540672 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 540672 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540674) (PairedIndex.edgeSet 540672) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83, 98, 117] (by decide +kernel) hpr

private theorem c14046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 645 → ¬ v t A B 1 → ¬ v t A B 15 → False := by
  intro p
  have hpr := (aux645.mp p) (PairedIndex.edgeSet 540674)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540674 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540674 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540674) (PairedIndex.edgeSet 540674) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 15] (by decide +kernel) hpr

private theorem c14047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 645 → ¬ v t A B 22 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  intro p
  have hpr := (aux645.mp p) (PairedIndex.edgeSet 540672)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540672 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540672 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540674) (PairedIndex.edgeSet 540672) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22, 37, 56] (by decide +kernel) hpr

private theorem c14088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 655 → ¬ v t A B 62 → False := by
  intro p
  have hpr := (aux655.mp p) (PairedIndex.edgeSet 1572882)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572882 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1572882 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572882) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62] (by decide +kernel) hpr

private theorem c14089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 655 → ¬ v t A B 83 → False := by
  intro p
  have hpr := (aux655.mp p) (PairedIndex.edgeSet 1572880)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572880 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1572880 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572880) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83] (by decide +kernel) hpr

private theorem c14090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 655 → ¬ v t A B 76 → False := by
  intro p
  have hpr := (aux655.mp p) (PairedIndex.edgeSet 1572866)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572866 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1572866 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572866) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [76] (by decide +kernel) hpr

private theorem c14092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 655 → ¬ v t A B 65 → False := by
  intro p
  have hpr := (aux655.mp p) (PairedIndex.edgeSet 1048594)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048594 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1048594 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1048594) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [65] (by decide +kernel) hpr

private theorem c14096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 655 → ¬ v t A B 64 → False := by
  intro p
  have hpr := (aux655.mp p) (PairedIndex.edgeSet 524306)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524306 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524306 1048576)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 524306) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [64] (by decide +kernel) hpr

private theorem c14097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 655 → ¬ v t A B 86 → False := by
  intro p
  have hpr := (aux655.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524304 1048578)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [86] (by decide +kernel) hpr

private theorem c14105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 1 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 1572882)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572882 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572882 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572882) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1] (by decide +kernel) hpr

private theorem c14106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 22 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 1572880)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572880 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572880 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572880) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22] (by decide +kernel) hpr

private theorem c14107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 15 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 1572866)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572866 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572866 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572866) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [15] (by decide +kernel) hpr

private theorem c14108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 1572864)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1572864 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1572864 18)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1572864) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [37, 56] (by decide +kernel) hpr

private theorem c14109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 4 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 1048594)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048594 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048594 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1048594) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [4] (by decide +kernel) hpr

private theorem c14110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 26 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 1048592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048592 524290)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 1048592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [26] (by decide +kernel) hpr

private theorem c14113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 3 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 524306)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524306 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524306 1048576)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 524306) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [3] (by decide +kernel) hpr

private theorem c14114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 657 → ¬ v t A B 25 → False := by
  intro p
  have hpr := (aux657.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524304 1048578)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1572882) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [25] (by decide +kernel) hpr

private theorem c14122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 659 → ¬ v t A B 62 → False := by
  intro p
  have hpr := (aux659.mp p) (PairedIndex.edgeSet 1064978)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064978 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1064978 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064978) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62] (by decide +kernel) hpr

private theorem c14123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 659 → ¬ v t A B 83 → False := by
  intro p
  have hpr := (aux659.mp p) (PairedIndex.edgeSet 1064976)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064976 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1064976 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064976) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83] (by decide +kernel) hpr

private theorem c14124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 659 → ¬ v t A B 76 → False := by
  intro p
  have hpr := (aux659.mp p) (PairedIndex.edgeSet 1064962)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064962 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1064962 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064962) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [76] (by decide +kernel) hpr

private theorem c14126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 659 → ¬ v t A B 65 → False := by
  intro p
  have hpr := (aux659.mp p) (PairedIndex.edgeSet 1048594)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048594 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1048594 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1048594) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [65] (by decide +kernel) hpr

private theorem c14139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 661 → ¬ v t A B 1 → False := by
  intro p
  have hpr := (aux661.mp p) (PairedIndex.edgeSet 1064978)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064978 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064978 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064978) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1] (by decide +kernel) hpr

private theorem c14140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 661 → ¬ v t A B 22 → False := by
  intro p
  have hpr := (aux661.mp p) (PairedIndex.edgeSet 1064976)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064976 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064976 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064976) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22] (by decide +kernel) hpr

private theorem c14141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 661 → ¬ v t A B 15 → False := by
  intro p
  have hpr := (aux661.mp p) (PairedIndex.edgeSet 1064962)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064962 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064962 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064962) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [15] (by decide +kernel) hpr

private theorem c14142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 661 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  intro p
  have hpr := (aux661.mp p) (PairedIndex.edgeSet 1064960)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1064960 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1064960 18)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1064960) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [37, 56] (by decide +kernel) hpr

private theorem c14143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 661 → ¬ v t A B 4 → False := by
  intro p
  have hpr := (aux661.mp p) (PairedIndex.edgeSet 1048594)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048594 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048594 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1048594) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [4] (by decide +kernel) hpr

private theorem c14144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 661 → ¬ v t A B 26 → False := by
  intro p
  have hpr := (aux661.mp p) (PairedIndex.edgeSet 1048592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048592 16386)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1064978) (PairedIndex.edgeSet 1048592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [26] (by decide +kernel) hpr

private theorem c14156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 663 → ¬ v t A B 62 → ¬ v t A B 65 → False := by
  intro p
  have hpr := (aux663.mp p) (PairedIndex.edgeSet 1048594)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048594 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1048594 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1048594) (PairedIndex.edgeSet 1048594) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 65] (by decide +kernel) hpr

private theorem c14157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 663 → ¬ v t A B 83 → ¬ v t A B 87 → False := by
  intro p
  have hpr := (aux663.mp p) (PairedIndex.edgeSet 1048592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 1048592 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1048594) (PairedIndex.edgeSet 1048592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83, 87] (by decide +kernel) hpr

private theorem c14166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 665 → ¬ v t A B 1 → ¬ v t A B 4 → False := by
  intro p
  have hpr := (aux665.mp p) (PairedIndex.edgeSet 1048594)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048594 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048594 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1048594) (PairedIndex.edgeSet 1048594) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 4] (by decide +kernel) hpr

private theorem c14167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 665 → ¬ v t A B 22 → ¬ v t A B 26 → False := by
  intro p
  have hpr := (aux665.mp p) (PairedIndex.edgeSet 1048592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048592 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1048594) (PairedIndex.edgeSet 1048592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22, 26] (by decide +kernel) hpr

private theorem c14176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 667 → ¬ v t A B 62 → False := by
  intro p
  have hpr := (aux667.mp p) (PairedIndex.edgeSet 540690)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540690 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 540690 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540690) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62] (by decide +kernel) hpr

private theorem c14177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 667 → ¬ v t A B 83 → False := by
  intro p
  have hpr := (aux667.mp p) (PairedIndex.edgeSet 540688)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540688 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 540688 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540688) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83] (by decide +kernel) hpr

private theorem c14178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 667 → ¬ v t A B 76 → False := by
  intro p
  have hpr := (aux667.mp p) (PairedIndex.edgeSet 540674)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540674 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 540674 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540674) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [76] (by decide +kernel) hpr

private theorem c14180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 667 → ¬ v t A B 64 → False := by
  intro p
  have hpr := (aux667.mp p) (PairedIndex.edgeSet 524306)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524306 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524306 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 524306) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [64] (by decide +kernel) hpr

private theorem c14181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 667 → ¬ v t A B 86 → False := by
  intro p
  have hpr := (aux667.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524304 16386)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [86] (by decide +kernel) hpr

private theorem c14193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 669 → ¬ v t A B 1 → False := by
  intro p
  have hpr := (aux669.mp p) (PairedIndex.edgeSet 540690)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540690 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540690 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540690) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1] (by decide +kernel) hpr

private theorem c14194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 669 → ¬ v t A B 22 → False := by
  intro p
  have hpr := (aux669.mp p) (PairedIndex.edgeSet 540688)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540688 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540688 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540688) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22] (by decide +kernel) hpr

private theorem c14195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 669 → ¬ v t A B 15 → False := by
  intro p
  have hpr := (aux669.mp p) (PairedIndex.edgeSet 540674)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540674 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540674 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540674) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [15] (by decide +kernel) hpr

private theorem c14196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 669 → ¬ v t A B 37 → ¬ v t A B 56 → False := by
  intro p
  have hpr := (aux669.mp p) (PairedIndex.edgeSet 540672)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 540672 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 4 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 540672 18)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 540672) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [37, 56] (by decide +kernel) hpr

private theorem c14197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 669 → ¬ v t A B 3 → False := by
  intro p
  have hpr := (aux669.mp p) (PairedIndex.edgeSet 524306)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524306 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524306 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 524306) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [3] (by decide +kernel) hpr

private theorem c14198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 669 → ¬ v t A B 25 → False := by
  intro p
  have hpr := (aux669.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524304 16386)
    (fun q => Paired.Supports (PairedIndex.edgeSet 540690) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [25] (by decide +kernel) hpr

private theorem c14210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 671 → ¬ v t A B 62 → ¬ v t A B 64 → False := by
  intro p
  have hpr := (aux671.mp p) (PairedIndex.edgeSet 524306)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524306 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524306 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 524306) (PairedIndex.edgeSet 524306) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 64] (by decide +kernel) hpr

private theorem c14211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 671 → ¬ v t A B 83 → ¬ v t A B 86 → False := by
  intro p
  have hpr := (aux671.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524304 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 524306) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [83, 86] (by decide +kernel) hpr

private theorem c14220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 673 → ¬ v t A B 1 → ¬ v t A B 3 → False := by
  intro p
  have hpr := (aux673.mp p) (PairedIndex.edgeSet 524306)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524306 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524306 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 524306) (PairedIndex.edgeSet 524306) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 3] (by decide +kernel) hpr

private theorem c14221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 673 → ¬ v t A B 22 → ¬ v t A B 25 → False := by
  intro p
  have hpr := (aux673.mp p) (PairedIndex.edgeSet 524304)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524304 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524304 2)
    (fun q => Paired.Supports (PairedIndex.edgeSet 524306) (PairedIndex.edgeSet 524304) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [22, 25] (by decide +kernel) hpr

private theorem c14230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 675 → ¬ v t A B 62 → ¬ v t A B 63 → False := by
  intro p
  have hpr := (aux675.mp p) (PairedIndex.edgeSet 16402)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 16402 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 16402 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 16402) (PairedIndex.edgeSet 16402) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 63] (by decide +kernel) hpr

private theorem c14240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 677 → ¬ v t A B 1 → ¬ v t A B 2 → False := by
  intro p
  have hpr := (aux677.mp p) (PairedIndex.edgeSet 16402)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 16402 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 4 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 16402 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 16402) (PairedIndex.edgeSet 16402) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 2] (by decide +kernel) hpr

private theorem c14244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 677 → ¬ v t A B 3 → ¬ v t A B 4 → ¬ v t A B 5 → False := by
  intro p
  have hpr := (aux677.mp p) (PairedIndex.edgeSet 18)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 18 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 18 16384)
    (fun q => Paired.Supports (PairedIndex.edgeSet 16402) (PairedIndex.edgeSet 18) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [3, 4, 5] (by decide +kernel) hpr

private theorem c14363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 731 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 731 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 731 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 731 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 731 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 731 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 732 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 732 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 732 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 732 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 732 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 732 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 733 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 733 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 733 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 734 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux734.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 734 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux734.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 734 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux734.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 735 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux735.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 735 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux735.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 735 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux735.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 736 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux736.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 736 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux736.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 736 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux736.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 737 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 737 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 737 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 737 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 737 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 738 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux738.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 738 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux738.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 738 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux738.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 738 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux738.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 738 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux738.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 739 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux739.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 739 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux739.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 739 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux739.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 740 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux740.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 740 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux740.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 740 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux740.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 741 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 741 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 741 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 741 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 742 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux742.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 742 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux742.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 742 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux742.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 742 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux742.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 743 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 743 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 743 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 743 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 743 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 744 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 744 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 744 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 744 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 744 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 745 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 745 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 745 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 745 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 745 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 745 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 746 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux746.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 746 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux746.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 746 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux746.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 746 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux746.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 747 → ¬ v t A B 607 → False := by
  intro p deny
  exact deny (aux607.mpr (aux747.mp p).2)

private theorem c14480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 747 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux747.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 748 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux748.mp p).2)

private theorem c14482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 748 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux748.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 749 → ¬ v t A B 611 → False := by
  intro p deny
  exact deny (aux611.mpr (aux749.mp p).2)

private theorem c14484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 749 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux749.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 750 → ¬ v t A B 613 → False := by
  intro p deny
  exact deny (aux613.mpr (aux750.mp p).2)

private theorem c14486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 750 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux750.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 751 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux751.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 751 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux751.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 751 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux751.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 752 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux752.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 752 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux752.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 752 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux752.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 753 → ¬ v t A B 619 → False := by
  intro p deny
  exact deny (aux619.mpr (aux753.mp p).2)

private theorem c14496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 753 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux753.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 754 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux754.mp p).2)

private theorem c14498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 754 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux754.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 755 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 755 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 755 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 756 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux756.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 756 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux756.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 756 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux756.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 757 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux757.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 757 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux757.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 757 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux757.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 758 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux758.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 758 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux758.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 758 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux758.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 759 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux759.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 759 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux759.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 759 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux759.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 760 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux760.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 760 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux760.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 760 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux760.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 760 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux760.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 761 → ¬ v t A B 633 → False := by
  intro p deny
  exact deny (aux633.mpr (aux761.mp p).2)

private theorem c14532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 761 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux761.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 762 → ¬ v t A B 635 → False := by
  intro p deny
  exact deny (aux635.mpr (aux762.mp p).2)

private theorem c14534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 762 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux762.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 763 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux763.mp p).2)

private theorem c14536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 763 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux763.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 764 → ¬ v t A B 639 → False := by
  intro p deny
  exact deny (aux639.mpr (aux764.mp p).2)

private theorem c14538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 764 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux764.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 765 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux765.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 765 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux765.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 766 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux766.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 766 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux766.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 767 → ¬ v t A B 643 → False := by
  intro p deny
  exact deny (aux643.mpr (aux767.mp p).2)

private theorem c14548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 767 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux767.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 768 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux768.mp p).2)

private theorem c14550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 768 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux768.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 769 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux769.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 769 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux769.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 770 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux770.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 770 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux770.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 771 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux771.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 771 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux771.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 771 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux771.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 772 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux772.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 772 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux772.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 772 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux772.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 773 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux773.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 773 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux773.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 773 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux773.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 774 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux774.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 774 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux774.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 775 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux775.mp p).2)

private theorem c14576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 776 → ¬ v t A B 657 → False := by
  intro p deny
  exact deny (aux657.mpr (aux776.mp p).2)

private theorem c14577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 777 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux777.mp p).2)

private theorem c14578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 778 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux778.mp p).2)

private theorem c14579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 779 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux779.mp p).2)

private theorem c14580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 779 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux779.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 780 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux780.mp p).2)

private theorem c14582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 780 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux780.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 781 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux781.mp p).2)

private theorem c14584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 782 → ¬ v t A B 669 → False := by
  intro p deny
  exact deny (aux669.mpr (aux782.mp p).2)

private theorem c14585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 783 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux783.mp p).2)

private theorem c14586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 783 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux783.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 784 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux784.mp p).2)

private theorem c14588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 784 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux784.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 785 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux785.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 786 → ¬ v t A B 677 → False := by
  intro p deny
  exact deny (aux677.mpr (aux786.mp p).2)

private theorem c14592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 786 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux786.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 2, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 2 → ¬ v t A B 731 → ¬ v t A B 733 → ¬ v t A B 735 → ¬ v t A B 737 → ¬ v t A B 739 → ¬ v t A B 741 → ¬ v t A B 743 → ¬ v t A B 745 → ¬ v t A B 747 → ¬ v t A B 749 → ¬ v t A B 751 → ¬ v t A B 753 → ¬ v t A B 755 → ¬ v t A B 757 → ¬ v t A B 759 → ¬ v t A B 761 → ¬ v t A B 763 → ¬ v t A B 765 → ¬ v t A B 767 → ¬ v t A B 769 → ¬ v t A B 771 → ¬ v t A B 773 → ¬ v t A B 775 → ¬ v t A B 777 → ¬ v t A B 779 → ¬ v t A B 781 → ¬ v t A B 783 → ¬ v t A B 785 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 2, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 731), (1572864, 733), (1064960, 735), (1048576, 737), (540672, 739), (524288, 741), (16384, 743), (16, 745), (1572880, 747), (1064976, 749), (1048592, 751), (540688, 753), (524304, 755), (16400, 757), (2, 759), (1572866, 761), (1064962, 763), (1048578, 765), (540674, 767), (524290, 769), (16386, 771), (18, 773), (1572882, 775), (1064978, 777), (1048594, 779), (540690, 781), (524306, 783), (16402, 785)]
    (RawFast.sound_cons (P := P) aux731.mpr (RawFast.sound_cons (P := P) aux733.mpr (RawFast.sound_cons (P := P) aux735.mpr (RawFast.sound_cons (P := P) aux737.mpr (RawFast.sound_cons (P := P) aux739.mpr (RawFast.sound_cons (P := P) aux741.mpr (RawFast.sound_cons (P := P) aux743.mpr (RawFast.sound_cons (P := P) aux745.mpr (RawFast.sound_cons (P := P) aux747.mpr (RawFast.sound_cons (P := P) aux749.mpr (RawFast.sound_cons (P := P) aux751.mpr (RawFast.sound_cons (P := P) aux753.mpr (RawFast.sound_cons (P := P) aux755.mpr (RawFast.sound_cons (P := P) aux757.mpr (RawFast.sound_cons (P := P) aux759.mpr (RawFast.sound_cons (P := P) aux761.mpr (RawFast.sound_cons (P := P) aux763.mpr (RawFast.sound_cons (P := P) aux765.mpr (RawFast.sound_cons (P := P) aux767.mpr (RawFast.sound_cons (P := P) aux769.mpr (RawFast.sound_cons (P := P) aux771.mpr (RawFast.sound_cons (P := P) aux773.mpr (RawFast.sound_cons (P := P) aux775.mpr (RawFast.sound_cons (P := P) aux777.mpr (RawFast.sound_cons (P := P) aux779.mpr (RawFast.sound_cons (P := P) aux781.mpr (RawFast.sound_cons (P := P) aux783.mpr (RawFast.sound_cons (P := P) aux785.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [731, 733, 735, 737, 739, 741, 743, 745, 747, 749, 751, 753, 755, 757, 759, 761, 763, 765, 767, 769, 771, 773, 775, 777, 779, 781, 783, 785] (by decide +kernel)

private theorem c14594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 63 → ¬ v t A B 732 → ¬ v t A B 734 → ¬ v t A B 736 → ¬ v t A B 738 → ¬ v t A B 740 → ¬ v t A B 742 → ¬ v t A B 744 → ¬ v t A B 746 → ¬ v t A B 748 → ¬ v t A B 750 → ¬ v t A B 752 → ¬ v t A B 754 → ¬ v t A B 756 → ¬ v t A B 758 → ¬ v t A B 760 → ¬ v t A B 762 → ¬ v t A B 764 → ¬ v t A B 766 → ¬ v t A B 768 → ¬ v t A B 770 → ¬ v t A B 772 → ¬ v t A B 774 → ¬ v t A B 776 → ¬ v t A B 778 → ¬ v t A B 780 → ¬ v t A B 782 → ¬ v t A B 784 → ¬ v t A B 786 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 2, 3]) pair_0 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 1 63 [0, 1, 0, 1, 2, 2, 3] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 2, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 732), (1572864, 734), (1064960, 736), (1048576, 738), (540672, 740), (524288, 742), (16384, 744), (16, 746), (1572880, 748), (1064976, 750), (1048592, 752), (540688, 754), (524304, 756), (16400, 758), (2, 760), (1572866, 762), (1064962, 764), (1048578, 766), (540674, 768), (524290, 770), (16386, 772), (18, 774), (1572882, 776), (1064978, 778), (1048594, 780), (540690, 782), (524306, 784), (16402, 786)]
    (RawFast.sound_cons (P := P) aux732.mpr (RawFast.sound_cons (P := P) aux734.mpr (RawFast.sound_cons (P := P) aux736.mpr (RawFast.sound_cons (P := P) aux738.mpr (RawFast.sound_cons (P := P) aux740.mpr (RawFast.sound_cons (P := P) aux742.mpr (RawFast.sound_cons (P := P) aux744.mpr (RawFast.sound_cons (P := P) aux746.mpr (RawFast.sound_cons (P := P) aux748.mpr (RawFast.sound_cons (P := P) aux750.mpr (RawFast.sound_cons (P := P) aux752.mpr (RawFast.sound_cons (P := P) aux754.mpr (RawFast.sound_cons (P := P) aux756.mpr (RawFast.sound_cons (P := P) aux758.mpr (RawFast.sound_cons (P := P) aux760.mpr (RawFast.sound_cons (P := P) aux762.mpr (RawFast.sound_cons (P := P) aux764.mpr (RawFast.sound_cons (P := P) aux766.mpr (RawFast.sound_cons (P := P) aux768.mpr (RawFast.sound_cons (P := P) aux770.mpr (RawFast.sound_cons (P := P) aux772.mpr (RawFast.sound_cons (P := P) aux774.mpr (RawFast.sound_cons (P := P) aux776.mpr (RawFast.sound_cons (P := P) aux778.mpr (RawFast.sound_cons (P := P) aux780.mpr (RawFast.sound_cons (P := P) aux782.mpr (RawFast.sound_cons (P := P) aux784.mpr (RawFast.sound_cons (P := P) aux786.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [732, 734, 736, 738, 740, 742, 744, 746, 748, 750, 752, 754, 756, 758, 760, 762, 764, 766, 768, 770, 772, 774, 776, 778, 780, 782, 784, 786] (by decide +kernel)

private theorem c14896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 897 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 897 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 897 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 897 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 897 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 897 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 898 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux898.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 898 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux898.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 898 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux898.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 899 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux899.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 900 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux900.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 901 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux901.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 902 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux902.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 903 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux903.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 904 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux904.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 905 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux905.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 906 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux906.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 907 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux907.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 907 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux907.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 907 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux907.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 907 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux907.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 908 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux908.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 908 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux908.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 909 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux909.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 909 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux909.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 909 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux909.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 910 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux910.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 910 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux910.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 911 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 911 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c14999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 911 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 911 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 911 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 911 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux911.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 912 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux912.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 912 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux912.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 912 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux912.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 607 → False := by
  intro p deny
  exact deny (aux607.mpr (aux913.mp p).2)

private theorem c15012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 913 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux913.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 914 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux914.mp p).2)

private theorem c15014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 914 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux914.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 611 → False := by
  intro p deny
  exact deny (aux611.mpr (aux915.mp p).2)

private theorem c15016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 915 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux915.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 613 → False := by
  intro p deny
  exact deny (aux613.mpr (aux916.mp p).2)

private theorem c15018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 916 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux916.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 917 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux917.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 918 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux918.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 619 → False := by
  intro p deny
  exact deny (aux619.mpr (aux919.mp p).2)

private theorem c15028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 919 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux919.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux920.mp p).2)

private theorem c15030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 920 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux920.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 921 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux921.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 921 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux921.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 921 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux921.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 922 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux922.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 922 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux922.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 923 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux923.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 923 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux923.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 923 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux923.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 924 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux924.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 924 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux924.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 925 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 925 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 925 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 925 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 925 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 926 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux926.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 926 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux926.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 926 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux926.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 633 → False := by
  intro p deny
  exact deny (aux633.mpr (aux927.mp p).2)

private theorem c15064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 927 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux927.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 635 → False := by
  intro p deny
  exact deny (aux635.mpr (aux928.mp p).2)

private theorem c15067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux929.mp p).2)

private theorem c15068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 929 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux929.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 639 → False := by
  intro p deny
  exact deny (aux639.mpr (aux930.mp p).2)

private theorem c15072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 931 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux931.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 931 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux931.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 931 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux931.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 932 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux932.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 932 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux932.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 17 79 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 932 → ¬ v t A B 63 → False := by
  intro p deny
  have hsw := (aux932.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 1 63 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 643 → False := by
  intro p deny
  exact deny (aux643.mpr (aux933.mp p).2)

private theorem c15080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 933 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux933.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux934.mp p).2)

private theorem c15084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 935 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux935.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 935 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux935.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 935 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux935.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 936 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux936.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 936 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux936.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 937 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux937.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 937 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux937.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 937 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux937.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 938 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux938.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 17 79 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 938 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux938.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 939 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux939.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 939 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux939.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 939 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux939.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 940 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux940.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 940 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux940.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux941.mp p).2)

private theorem c15108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 942 → ¬ v t A B 657 → False := by
  intro p deny
  exact deny (aux657.mpr (aux942.mp p).2)

private theorem c15109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux943.mp p).2)

private theorem c15110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux944.mp p).2)

private theorem c15111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux945.mp p).2)

private theorem c15112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 945 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux945.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux946.mp p).2)

private theorem c15115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux947.mp p).2)

private theorem c15116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 948 → ¬ v t A B 669 → False := by
  intro p deny
  exact deny (aux669.mpr (aux948.mp p).2)

private theorem c15117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux949.mp p).2)

private theorem c15118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 949 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux949.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux950.mp p).2)

private theorem c15120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 950 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux950.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 951 → ¬ v t A B 675 → False := by
  intro p deny
  exact deny (aux675.mpr (aux951.mp p).2)

private theorem c15122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 951 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux951.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 677 → False := by
  intro p deny
  exact deny (aux677.mpr (aux952.mp p).2)

private theorem c15124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 952 → ¬ v t A B 65 → False := by
  intro p deny
  have hsw := (aux952.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3 → ¬ v t A B 897 → ¬ v t A B 899 → ¬ v t A B 901 → ¬ v t A B 903 → ¬ v t A B 905 → ¬ v t A B 907 → ¬ v t A B 909 → ¬ v t A B 911 → ¬ v t A B 913 → ¬ v t A B 915 → ¬ v t A B 917 → ¬ v t A B 919 → ¬ v t A B 921 → ¬ v t A B 923 → ¬ v t A B 925 → ¬ v t A B 927 → ¬ v t A B 929 → ¬ v t A B 931 → ¬ v t A B 933 → ¬ v t A B 935 → ¬ v t A B 937 → ¬ v t A B 939 → ¬ v t A B 941 → ¬ v t A B 943 → ¬ v t A B 945 → ¬ v t A B 947 → ¬ v t A B 949 → ¬ v t A B 951 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 897), (1572864, 899), (1064960, 901), (1048576, 903), (540672, 905), (524288, 907), (16384, 909), (16, 911), (1572880, 913), (1064976, 915), (1048592, 917), (540688, 919), (524304, 921), (16400, 923), (2, 925), (1572866, 927), (1064962, 929), (1048578, 931), (540674, 933), (524290, 935), (16386, 937), (18, 939), (1572882, 941), (1064978, 943), (1048594, 945), (540690, 947), (524306, 949), (16402, 951)]
    (RawFast.sound_cons (P := P) aux897.mpr (RawFast.sound_cons (P := P) aux899.mpr (RawFast.sound_cons (P := P) aux901.mpr (RawFast.sound_cons (P := P) aux903.mpr (RawFast.sound_cons (P := P) aux905.mpr (RawFast.sound_cons (P := P) aux907.mpr (RawFast.sound_cons (P := P) aux909.mpr (RawFast.sound_cons (P := P) aux911.mpr (RawFast.sound_cons (P := P) aux913.mpr (RawFast.sound_cons (P := P) aux915.mpr (RawFast.sound_cons (P := P) aux917.mpr (RawFast.sound_cons (P := P) aux919.mpr (RawFast.sound_cons (P := P) aux921.mpr (RawFast.sound_cons (P := P) aux923.mpr (RawFast.sound_cons (P := P) aux925.mpr (RawFast.sound_cons (P := P) aux927.mpr (RawFast.sound_cons (P := P) aux929.mpr (RawFast.sound_cons (P := P) aux931.mpr (RawFast.sound_cons (P := P) aux933.mpr (RawFast.sound_cons (P := P) aux935.mpr (RawFast.sound_cons (P := P) aux937.mpr (RawFast.sound_cons (P := P) aux939.mpr (RawFast.sound_cons (P := P) aux941.mpr (RawFast.sound_cons (P := P) aux943.mpr (RawFast.sound_cons (P := P) aux945.mpr (RawFast.sound_cons (P := P) aux947.mpr (RawFast.sound_cons (P := P) aux949.mpr (RawFast.sound_cons (P := P) aux951.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [897, 899, 901, 903, 905, 907, 909, 911, 913, 915, 917, 919, 921, 923, 925, 927, 929, 931, 933, 935, 937, 939, 941, 943, 945, 947, 949, 951] (by decide +kernel)

private theorem c15126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 64 → ¬ v t A B 898 → ¬ v t A B 900 → ¬ v t A B 902 → ¬ v t A B 904 → ¬ v t A B 906 → ¬ v t A B 908 → ¬ v t A B 910 → ¬ v t A B 912 → ¬ v t A B 914 → ¬ v t A B 916 → ¬ v t A B 918 → ¬ v t A B 920 → ¬ v t A B 922 → ¬ v t A B 924 → ¬ v t A B 926 → ¬ v t A B 928 → ¬ v t A B 930 → ¬ v t A B 932 → ¬ v t A B 934 → ¬ v t A B 936 → ¬ v t A B 938 → ¬ v t A B 940 → ¬ v t A B 942 → ¬ v t A B 944 → ¬ v t A B 946 → ¬ v t A B 948 → ¬ v t A B 950 → ¬ v t A B 952 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 898), (1572864, 900), (1064960, 902), (1048576, 904), (540672, 906), (524288, 908), (16384, 910), (16, 912), (1572880, 914), (1064976, 916), (1048592, 918), (540688, 920), (524304, 922), (16400, 924), (2, 926), (1572866, 928), (1064962, 930), (1048578, 932), (540674, 934), (524290, 936), (16386, 938), (18, 940), (1572882, 942), (1064978, 944), (1048594, 946), (540690, 948), (524306, 950), (16402, 952)]
    (RawFast.sound_cons (P := P) aux898.mpr (RawFast.sound_cons (P := P) aux900.mpr (RawFast.sound_cons (P := P) aux902.mpr (RawFast.sound_cons (P := P) aux904.mpr (RawFast.sound_cons (P := P) aux906.mpr (RawFast.sound_cons (P := P) aux908.mpr (RawFast.sound_cons (P := P) aux910.mpr (RawFast.sound_cons (P := P) aux912.mpr (RawFast.sound_cons (P := P) aux914.mpr (RawFast.sound_cons (P := P) aux916.mpr (RawFast.sound_cons (P := P) aux918.mpr (RawFast.sound_cons (P := P) aux920.mpr (RawFast.sound_cons (P := P) aux922.mpr (RawFast.sound_cons (P := P) aux924.mpr (RawFast.sound_cons (P := P) aux926.mpr (RawFast.sound_cons (P := P) aux928.mpr (RawFast.sound_cons (P := P) aux930.mpr (RawFast.sound_cons (P := P) aux932.mpr (RawFast.sound_cons (P := P) aux934.mpr (RawFast.sound_cons (P := P) aux936.mpr (RawFast.sound_cons (P := P) aux938.mpr (RawFast.sound_cons (P := P) aux940.mpr (RawFast.sound_cons (P := P) aux942.mpr (RawFast.sound_cons (P := P) aux944.mpr (RawFast.sound_cons (P := P) aux946.mpr (RawFast.sound_cons (P := P) aux948.mpr (RawFast.sound_cons (P := P) aux950.mpr (RawFast.sound_cons (P := P) aux952.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [898, 900, 902, 904, 906, 908, 910, 912, 914, 916, 918, 920, 922, 924, 926, 928, 930, 932, 934, 936, 938, 940, 942, 944, 946, 948, 950, 952] (by decide +kernel)

private theorem c15168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 973 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux973.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 974 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux974.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 975 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux975.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 976 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux976.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 977 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux977.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 978 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux978.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 979 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux979.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 980 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux980.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 982 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux982.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 984 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux984.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 985 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux985.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 986 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux986.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 987 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux987.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 988 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux988.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 4 66 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 989 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux989.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 990 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux990.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 4 66 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 991 → ¬ v t A B 5 → False := by
  intro p deny
  have hsw := (aux991.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 4 5 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 992 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux992.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 4 66 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 993 → ¬ v t A B 545 → False := by
  intro p deny
  exact deny (aux545.mpr (aux993.mp p).2)

private theorem c15238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 993 → ¬ v t A B 12 → False := by
  intro p deny
  have hsw := (aux993.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 11 12 [0, 1, 0, 2, 3, 1, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 547 → False := by
  intro p deny
  exact deny (aux547.mpr (aux994.mp p).2)

private theorem c15240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 994 → ¬ v t A B 73 → False := by
  intro p deny
  have hsw := (aux994.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 11 73 [0, 1, 0, 2, 3, 1, 3] (fun i => Paired.flip pair_2 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 995 → ¬ v t A B 62 → ¬ v t A B 64 → ¬ v t A B 76 → ¬ v t A B 79 → False := by
  intro p
  have hpr := (aux995.mp p) (PairedIndex.edgeSet 524290)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524290 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 61) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 524290 2048)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526338) (PairedIndex.edgeSet 524290) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [62, 64, 76, 79] (by decide +kernel) hpr

private theorem c15249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 996 → ¬ v t A B 995 → False := by
  intro p deny
  exact deny (aux995.mpr (aux996.mp p).2)

private theorem c15253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 997 → ¬ v t A B 1 → ¬ v t A B 3 → ¬ v t A B 15 → ¬ v t A B 18 → False := by
  intro p
  have hpr := (aux997.mp p) (PairedIndex.edgeSet 524290)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 524290 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 524290 2048)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526338) (PairedIndex.edgeSet 524290) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 3, 15, 18] (by decide +kernel) hpr

private theorem c15258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 998 → ¬ v t A B 997 → False := by
  intro p deny
  exact deny (aux997.mpr (aux998.mp p).2)

private theorem c15259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 999 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux999.mp p).2)

private theorem c15260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux1000.mp p).2)

private theorem c15261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3 → ¬ v t A B 973 → ¬ v t A B 975 → ¬ v t A B 977 → ¬ v t A B 979 → ¬ v t A B 982 → ¬ v t A B 985 → ¬ v t A B 987 → ¬ v t A B 989 → ¬ v t A B 991 → ¬ v t A B 993 → ¬ v t A B 996 → ¬ v t A B 999 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 973), (2048, 975), (16, 977), (524288, 979), (526336, 982), (524304, 985), (2, 987), (2050, 989), (18, 991), (524290, 993), (526338, 996), (524306, 999)]
    (RawFast.sound_cons (P := P) aux973.mpr (RawFast.sound_cons (P := P) aux975.mpr (RawFast.sound_cons (P := P) aux977.mpr (RawFast.sound_cons (P := P) aux979.mpr (RawFast.sound_cons (P := P) aux982.mpr (RawFast.sound_cons (P := P) aux985.mpr (RawFast.sound_cons (P := P) aux987.mpr (RawFast.sound_cons (P := P) aux989.mpr (RawFast.sound_cons (P := P) aux991.mpr (RawFast.sound_cons (P := P) aux993.mpr (RawFast.sound_cons (P := P) aux996.mpr (RawFast.sound_cons (P := P) aux999.mpr (RawFast.sound_nil (P := P))))))))))))))
    [973, 975, 977, 979, 982, 985, 987, 989, 991, 993, 996, 999] (by decide +kernel)

private theorem c15262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 64 → ¬ v t A B 974 → ¬ v t A B 976 → ¬ v t A B 978 → ¬ v t A B 980 → ¬ v t A B 984 → ¬ v t A B 986 → ¬ v t A B 988 → ¬ v t A B 990 → ¬ v t A B 992 → ¬ v t A B 994 → ¬ v t A B 998 → ¬ v t A B 1000 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 2]) pair_2 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 974), (2048, 976), (16, 978), (524288, 980), (526336, 984), (524304, 986), (2, 988), (2050, 990), (18, 992), (524290, 994), (526338, 998), (524306, 1000)]
    (RawFast.sound_cons (P := P) aux974.mpr (RawFast.sound_cons (P := P) aux976.mpr (RawFast.sound_cons (P := P) aux978.mpr (RawFast.sound_cons (P := P) aux980.mpr (RawFast.sound_cons (P := P) aux984.mpr (RawFast.sound_cons (P := P) aux986.mpr (RawFast.sound_cons (P := P) aux988.mpr (RawFast.sound_cons (P := P) aux990.mpr (RawFast.sound_cons (P := P) aux992.mpr (RawFast.sound_cons (P := P) aux994.mpr (RawFast.sound_cons (P := P) aux998.mpr (RawFast.sound_cons (P := P) aux1000.mpr (RawFast.sound_nil (P := P))))))))))))))
    [974, 976, 978, 980, 984, 986, 988, 990, 992, 994, 998, 1000] (by decide +kernel)

private theorem c15355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1047 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux1047.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1047 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1047.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1047 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1047.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1048 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux1048.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1048 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1048.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1048 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux1048.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1048 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1048.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1048 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1048.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1049 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1049.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1050 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1050.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1050 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1050.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1051 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1051.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1052 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1052.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1052 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1052.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1053 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux1053.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1053 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1053.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1053 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1053.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1054 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux1054.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1054 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1054.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1054 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1054.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1054 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux1054.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1055 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1055.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1056 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1056.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1056 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1056.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1057 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1057.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1058 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1058.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1058 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux1058.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1059 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1059.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1059 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux1059.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1060 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1060.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1060 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux1060.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1060 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1060.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1061 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1061.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1061 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1061.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1062 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1062.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1062 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux1062.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1062 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux1062.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1062 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1062.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1062 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux1062.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1063 → ¬ v t A B 607 → False := by
  intro p deny
  exact deny (aux607.mpr (aux1063.mp p).2)

private theorem c15472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1063 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1063.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1064 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux1064.mp p).2)

private theorem c15474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1064 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1064.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 611 → False := by
  intro p deny
  exact deny (aux611.mpr (aux1065.mp p).2)

private theorem c15476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1065 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1065.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1066 → ¬ v t A B 613 → False := by
  intro p deny
  exact deny (aux613.mpr (aux1066.mp p).2)

private theorem c15478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1066 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1066.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1067 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1067.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1067 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1067.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1068 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1068.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1068 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux1068.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1068 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux1068.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 619 → False := by
  intro p deny
  exact deny (aux619.mpr (aux1069.mp p).2)

private theorem c15488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1069 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1069.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1070 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux1070.mp p).2)

private theorem c15490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1070 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1070.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1071 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1071.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1072 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1072.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1072 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux1072.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1073 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux1073.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1073 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux1073.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1074 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1074.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1074 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux1074.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1074 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1074.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1075 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux1075.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1075 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux1075.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1075 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux1075.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1075 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1075.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1076 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1076.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1076 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux1076.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1076 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1076.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1076 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux1076.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1077 → ¬ v t A B 633 → False := by
  intro p deny
  exact deny (aux633.mpr (aux1077.mp p).2)

private theorem c15525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1078 → ¬ v t A B 635 → False := by
  intro p deny
  exact deny (aux635.mpr (aux1078.mp p).2)

private theorem c15526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1078 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1078.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1079 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux1079.mp p).2)

private theorem c15529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1080 → ¬ v t A B 639 → False := by
  intro p deny
  exact deny (aux639.mpr (aux1080.mp p).2)

private theorem c15530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1080 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1080.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1081 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux1081.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1081 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1081.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1082 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1082.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1082 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux1082.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1082 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux1082.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1083 → ¬ v t A B 643 → False := by
  intro p deny
  exact deny (aux643.mpr (aux1083.mp p).2)

private theorem c15541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1084 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux1084.mp p).2)

private theorem c15542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1084 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1084.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1085 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux1085.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1085 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux1085.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1085 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux1085.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1086 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1086.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1086 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux1086.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1086 → ¬ v t A B 63 → False := by
  intro p deny
  have hsw := (aux1086.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 1 63 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1087 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux1087.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1087 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux1087.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1088 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux1088.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1088 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1088.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1089 → ¬ v t A B 2 → False := by
  intro p deny
  have hsw := (aux1089.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1089 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux1089.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1089 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1089.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1090 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1090.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1090 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux1090.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1091 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux1091.mp p).2)

private theorem c15568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1092 → ¬ v t A B 657 → False := by
  intro p deny
  exact deny (aux657.mpr (aux1092.mp p).2)

private theorem c15569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux1093.mp p).2)

private theorem c15570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1094 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux1094.mp p).2)

private theorem c15571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux1095.mp p).2)

private theorem c15572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1095 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux1095.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1096 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux1096.mp p).2)

private theorem c15574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1096 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux1096.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1097 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux1097.mp p).2)

private theorem c15576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1098 → ¬ v t A B 669 → False := by
  intro p deny
  exact deny (aux669.mpr (aux1098.mp p).2)

private theorem c15577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1099 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux1099.mp p).2)

private theorem c15579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1100 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux1100.mp p).2)

private theorem c15580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1100 → ¬ v t A B 63 → False := by
  intro p deny
  have hsw := (aux1100.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 1 63 [0, 1, 0, 1, 2, 2, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1101 → ¬ v t A B 675 → False := by
  intro p deny
  exact deny (aux675.mpr (aux1101.mp p).2)

private theorem c15582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1101 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux1101.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1102 → ¬ v t A B 677 → False := by
  intro p deny
  exact deny (aux677.mpr (aux1102.mp p).2)

private theorem c15584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1102 → ¬ v t A B 64 → False := by
  intro p deny
  have hsw := (aux1102.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 2 64 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 4 → ¬ v t A B 1047 → ¬ v t A B 1049 → ¬ v t A B 1051 → ¬ v t A B 1053 → ¬ v t A B 1055 → ¬ v t A B 1057 → ¬ v t A B 1059 → ¬ v t A B 1061 → ¬ v t A B 1063 → ¬ v t A B 1065 → ¬ v t A B 1067 → ¬ v t A B 1069 → ¬ v t A B 1071 → ¬ v t A B 1073 → ¬ v t A B 1075 → ¬ v t A B 1077 → ¬ v t A B 1079 → ¬ v t A B 1081 → ¬ v t A B 1083 → ¬ v t A B 1085 → ¬ v t A B 1087 → ¬ v t A B 1089 → ¬ v t A B 1091 → ¬ v t A B 1093 → ¬ v t A B 1095 → ¬ v t A B 1097 → ¬ v t A B 1099 → ¬ v t A B 1101 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 1047), (1572864, 1049), (1064960, 1051), (1048576, 1053), (540672, 1055), (524288, 1057), (16384, 1059), (16, 1061), (1572880, 1063), (1064976, 1065), (1048592, 1067), (540688, 1069), (524304, 1071), (16400, 1073), (2, 1075), (1572866, 1077), (1064962, 1079), (1048578, 1081), (540674, 1083), (524290, 1085), (16386, 1087), (18, 1089), (1572882, 1091), (1064978, 1093), (1048594, 1095), (540690, 1097), (524306, 1099), (16402, 1101)]
    (RawFast.sound_cons (P := P) aux1047.mpr (RawFast.sound_cons (P := P) aux1049.mpr (RawFast.sound_cons (P := P) aux1051.mpr (RawFast.sound_cons (P := P) aux1053.mpr (RawFast.sound_cons (P := P) aux1055.mpr (RawFast.sound_cons (P := P) aux1057.mpr (RawFast.sound_cons (P := P) aux1059.mpr (RawFast.sound_cons (P := P) aux1061.mpr (RawFast.sound_cons (P := P) aux1063.mpr (RawFast.sound_cons (P := P) aux1065.mpr (RawFast.sound_cons (P := P) aux1067.mpr (RawFast.sound_cons (P := P) aux1069.mpr (RawFast.sound_cons (P := P) aux1071.mpr (RawFast.sound_cons (P := P) aux1073.mpr (RawFast.sound_cons (P := P) aux1075.mpr (RawFast.sound_cons (P := P) aux1077.mpr (RawFast.sound_cons (P := P) aux1079.mpr (RawFast.sound_cons (P := P) aux1081.mpr (RawFast.sound_cons (P := P) aux1083.mpr (RawFast.sound_cons (P := P) aux1085.mpr (RawFast.sound_cons (P := P) aux1087.mpr (RawFast.sound_cons (P := P) aux1089.mpr (RawFast.sound_cons (P := P) aux1091.mpr (RawFast.sound_cons (P := P) aux1093.mpr (RawFast.sound_cons (P := P) aux1095.mpr (RawFast.sound_cons (P := P) aux1097.mpr (RawFast.sound_cons (P := P) aux1099.mpr (RawFast.sound_cons (P := P) aux1101.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [1047, 1049, 1051, 1053, 1055, 1057, 1059, 1061, 1063, 1065, 1067, 1069, 1071, 1073, 1075, 1077, 1079, 1081, 1083, 1085, 1087, 1089, 1091, 1093, 1095, 1097, 1099, 1101] (by decide +kernel)

private theorem c15586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 65 → ¬ v t A B 1048 → ¬ v t A B 1050 → ¬ v t A B 1052 → ¬ v t A B 1054 → ¬ v t A B 1056 → ¬ v t A B 1058 → ¬ v t A B 1060 → ¬ v t A B 1062 → ¬ v t A B 1064 → ¬ v t A B 1066 → ¬ v t A B 1068 → ¬ v t A B 1070 → ¬ v t A B 1072 → ¬ v t A B 1074 → ¬ v t A B 1076 → ¬ v t A B 1078 → ¬ v t A B 1080 → ¬ v t A B 1082 → ¬ v t A B 1084 → ¬ v t A B 1086 → ¬ v t A B 1088 → ¬ v t A B 1090 → ¬ v t A B 1092 → ¬ v t A B 1094 → ¬ v t A B 1096 → ¬ v t A B 1098 → ¬ v t A B 1100 → ¬ v t A B 1102 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_0 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 1048), (1572864, 1050), (1064960, 1052), (1048576, 1054), (540672, 1056), (524288, 1058), (16384, 1060), (16, 1062), (1572880, 1064), (1064976, 1066), (1048592, 1068), (540688, 1070), (524304, 1072), (16400, 1074), (2, 1076), (1572866, 1078), (1064962, 1080), (1048578, 1082), (540674, 1084), (524290, 1086), (16386, 1088), (18, 1090), (1572882, 1092), (1064978, 1094), (1048594, 1096), (540690, 1098), (524306, 1100), (16402, 1102)]
    (RawFast.sound_cons (P := P) aux1048.mpr (RawFast.sound_cons (P := P) aux1050.mpr (RawFast.sound_cons (P := P) aux1052.mpr (RawFast.sound_cons (P := P) aux1054.mpr (RawFast.sound_cons (P := P) aux1056.mpr (RawFast.sound_cons (P := P) aux1058.mpr (RawFast.sound_cons (P := P) aux1060.mpr (RawFast.sound_cons (P := P) aux1062.mpr (RawFast.sound_cons (P := P) aux1064.mpr (RawFast.sound_cons (P := P) aux1066.mpr (RawFast.sound_cons (P := P) aux1068.mpr (RawFast.sound_cons (P := P) aux1070.mpr (RawFast.sound_cons (P := P) aux1072.mpr (RawFast.sound_cons (P := P) aux1074.mpr (RawFast.sound_cons (P := P) aux1076.mpr (RawFast.sound_cons (P := P) aux1078.mpr (RawFast.sound_cons (P := P) aux1080.mpr (RawFast.sound_cons (P := P) aux1082.mpr (RawFast.sound_cons (P := P) aux1084.mpr (RawFast.sound_cons (P := P) aux1086.mpr (RawFast.sound_cons (P := P) aux1088.mpr (RawFast.sound_cons (P := P) aux1090.mpr (RawFast.sound_cons (P := P) aux1092.mpr (RawFast.sound_cons (P := P) aux1094.mpr (RawFast.sound_cons (P := P) aux1096.mpr (RawFast.sound_cons (P := P) aux1098.mpr (RawFast.sound_cons (P := P) aux1100.mpr (RawFast.sound_cons (P := P) aux1102.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [1048, 1050, 1052, 1054, 1056, 1058, 1060, 1062, 1064, 1066, 1068, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1084, 1086, 1088, 1090, 1092, 1094, 1096, 1098, 1100, 1102] (by decide +kernel)

private theorem c15636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1124 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1124.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1126 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1126.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1128 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1128.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1130 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1130.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1134 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1134.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1136 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux1136.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1138 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux1138.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 4 66 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1140 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux1140.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 4 66 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1142 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux1142.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 4 66 [0, 1, 0, 1, 2, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1144 → ¬ v t A B 543 → False := by
  intro p deny
  exact deny (aux543.mpr (aux1144.mp p).2)

private theorem c15700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1144 → ¬ v t A B 70 → False := by
  intro p deny
  have hsw := (aux1144.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 8 70 [0, 1, 0, 2, 1, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 1, 2, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c15713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 1147 → ¬ v t A B 1 → ¬ v t A B 4 → ¬ v t A B 15 → ¬ v t A B 19 → False := by
  intro p
  have hpr := (aux1147.mp p) (PairedIndex.edgeSet 1048578)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 1048578 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 4 | 5 => 5 | _ => 5) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 1048578 128)
    (fun q => Paired.Supports (PairedIndex.edgeSet 1048706) (PairedIndex.edgeSet 1048578) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [1, 4, 15, 19] (by decide +kernel) hpr

private theorem c15718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 1147 → False := by
  intro p deny
  exact deny (aux1147.mpr (aux1148.mp p).2)

private theorem c15720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux1150.mp p).2)

private theorem c15722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 65 → ¬ v t A B 1124 → ¬ v t A B 1126 → ¬ v t A B 1128 → ¬ v t A B 1130 → ¬ v t A B 1134 → ¬ v t A B 1136 → ¬ v t A B 1138 → ¬ v t A B 1140 → ¬ v t A B 1142 → ¬ v t A B 1144 → ¬ v t A B 1148 → ¬ v t A B 1150 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 0, 1, 2, 3, 3]) pair_3 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 3 65 [0, 1, 0, 1, 2, 3, 3] (blocks (IndexBasic.read [0, 1, 0, 1, 2, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 1124), (128, 1126), (16, 1128), (1048576, 1130), (1048704, 1134), (1048592, 1136), (2, 1138), (130, 1140), (18, 1142), (1048578, 1144), (1048706, 1148), (1048594, 1150)]
    (RawFast.sound_cons (P := P) aux1124.mpr (RawFast.sound_cons (P := P) aux1126.mpr (RawFast.sound_cons (P := P) aux1128.mpr (RawFast.sound_cons (P := P) aux1130.mpr (RawFast.sound_cons (P := P) aux1134.mpr (RawFast.sound_cons (P := P) aux1136.mpr (RawFast.sound_cons (P := P) aux1138.mpr (RawFast.sound_cons (P := P) aux1140.mpr (RawFast.sound_cons (P := P) aux1142.mpr (RawFast.sound_cons (P := P) aux1144.mpr (RawFast.sound_cons (P := P) aux1148.mpr (RawFast.sound_cons (P := P) aux1150.mpr (RawFast.sound_nil (P := P))))))))))))))
    [1124, 1126, 1128, 1130, 1134, 1136, 1138, 1140, 1142, 1144, 1148, 1150] (by decide +kernel)

private theorem c22835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3713 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux3713.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3713 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux3713.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3713 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3713.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3713 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3713.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3713 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3713.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3713 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3713.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3714 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3714.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3715 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3715.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3715 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3715.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3715 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3715.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3716 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3716.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3717 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3717.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3717 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3717.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3718 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3718.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3719 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3719.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3720 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3720.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3721 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3721.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3721 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3721.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3722 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3722.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3723 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3723.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3724 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3724.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3725 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux3725.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3725 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3725.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3725 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3725.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3725 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3725.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3726 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3726.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3727 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3727.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3727 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3727.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3728 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3728.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3729 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3729.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3729 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3729.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3730 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3730.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3731 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3731.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3732 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3732.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3733 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux3733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3733 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3733 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3733 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3733.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3734 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3734.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3735 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3735.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3735 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3735.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3736 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3736.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3737 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3737 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux3737.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3738 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3738.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3739 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux3739.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3740 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux3740.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3741 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3741 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c22996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3741 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3742 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3742.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3743 → ¬ v t A B 561 → False := by
  intro p deny
  exact deny (aux561.mpr (aux3743.mp p).2)

private theorem c23006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3743 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3743 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux3743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3743 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3744 → ¬ v t A B 563 → False := by
  intro p deny
  exact deny (aux563.mpr (aux3744.mp p).2)

private theorem c23010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3744 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux3744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3744 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux3744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3744 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux3744.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 17 79 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3745 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3746 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3746.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3747 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux3747.mp p).2)

private theorem c23018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3748 → ¬ v t A B 657 → False := by
  intro p deny
  exact deny (aux657.mpr (aux3748.mp p).2)

private theorem c23020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3749 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3749.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3750 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3750.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3751 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux3751.mp p).2)

private theorem c23024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3752 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux3752.mp p).2)

private theorem c23026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3753 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3753.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3753 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3753.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3754 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3754.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3755 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux3755.mp p).2)

private theorem c23034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3755 → ¬ v t A B 19 → False := by
  intro p deny
  have hsw := (aux3755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 18 19 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3756 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux3756.mp p).2)

private theorem c23036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3756 → ¬ v t A B 80 → False := by
  intro p deny
  have hsw := (aux3756.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 18 80 [0, 1, 0, 2, 3, 4, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3757 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3757.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3758 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3758.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3759 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux3759.mp p).2)

private theorem c23042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3760 → ¬ v t A B 669 → False := by
  intro p deny
  exact deny (aux669.mpr (aux3760.mp p).2)

private theorem c23044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3761 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3761.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3761 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3761.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3762 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3762.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3763 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux3763.mp p).2)

private theorem c23052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3763 → ¬ v t A B 18 → False := by
  intro p deny
  have hsw := (aux3763.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3764 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux3764.mp p).2)

private theorem c23054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3764 → ¬ v t A B 79 → False := by
  intro p deny
  have hsw := (aux3764.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 17 79 [0, 1, 0, 2, 3, 4, 3] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3765 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux3765.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3766 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux3766.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3767 → ¬ v t A B 675 → False := by
  intro p deny
  exact deny (aux675.mpr (aux3767.mp p).2)

private theorem c23064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3767 → ¬ v t A B 16 → False := by
  intro p deny
  have hsw := (aux3767.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 3768 → ¬ v t A B 677 → False := by
  intro p deny
  exact deny (aux677.mpr (aux3768.mp p).2)

private theorem c23066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 3768 → ¬ v t A B 77 → False := by
  intro p deny
  have hsw := (aux3768.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 15 77 [0, 1, 0, 2, 3, 3, 4] (fun i => Paired.flip pair_3 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 0, 2, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c23067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 15 → ¬ v t A B 3713 → ¬ v t A B 3715 → ¬ v t A B 3717 → ¬ v t A B 3719 → ¬ v t A B 3721 → ¬ v t A B 3723 → ¬ v t A B 3725 → ¬ v t A B 3727 → ¬ v t A B 3729 → ¬ v t A B 3731 → ¬ v t A B 3733 → ¬ v t A B 3735 → ¬ v t A B 3737 → ¬ v t A B 3739 → ¬ v t A B 3741 → ¬ v t A B 3743 → ¬ v t A B 3745 → ¬ v t A B 3747 → ¬ v t A B 3749 → ¬ v t A B 3751 → ¬ v t A B 3753 → ¬ v t A B 3755 → ¬ v t A B 3757 → ¬ v t A B 3759 → ¬ v t A B 3761 → ¬ v t A B 3763 → ¬ v t A B 3765 → ¬ v t A B 3767 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 0, 2, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 3713), (16, 3715), (1572864, 3717), (1572880, 3719), (1064960, 3721), (1064976, 3723), (1048576, 3725), (1048592, 3727), (540672, 3729), (540688, 3731), (524288, 3733), (524304, 3735), (16384, 3737), (16400, 3739), (2, 3741), (18, 3743), (1572866, 3745), (1572882, 3747), (1064962, 3749), (1064978, 3751), (1048578, 3753), (1048594, 3755), (540674, 3757), (540690, 3759), (524290, 3761), (524306, 3763), (16386, 3765), (16402, 3767)]
    (RawFast.sound_cons (P := P) aux3713.mpr (RawFast.sound_cons (P := P) aux3715.mpr (RawFast.sound_cons (P := P) aux3717.mpr (RawFast.sound_cons (P := P) aux3719.mpr (RawFast.sound_cons (P := P) aux3721.mpr (RawFast.sound_cons (P := P) aux3723.mpr (RawFast.sound_cons (P := P) aux3725.mpr (RawFast.sound_cons (P := P) aux3727.mpr (RawFast.sound_cons (P := P) aux3729.mpr (RawFast.sound_cons (P := P) aux3731.mpr (RawFast.sound_cons (P := P) aux3733.mpr (RawFast.sound_cons (P := P) aux3735.mpr (RawFast.sound_cons (P := P) aux3737.mpr (RawFast.sound_cons (P := P) aux3739.mpr (RawFast.sound_cons (P := P) aux3741.mpr (RawFast.sound_cons (P := P) aux3743.mpr (RawFast.sound_cons (P := P) aux3745.mpr (RawFast.sound_cons (P := P) aux3747.mpr (RawFast.sound_cons (P := P) aux3749.mpr (RawFast.sound_cons (P := P) aux3751.mpr (RawFast.sound_cons (P := P) aux3753.mpr (RawFast.sound_cons (P := P) aux3755.mpr (RawFast.sound_cons (P := P) aux3757.mpr (RawFast.sound_cons (P := P) aux3759.mpr (RawFast.sound_cons (P := P) aux3761.mpr (RawFast.sound_cons (P := P) aux3763.mpr (RawFast.sound_cons (P := P) aux3765.mpr (RawFast.sound_cons (P := P) aux3767.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [3713, 3715, 3717, 3719, 3721, 3723, 3725, 3727, 3729, 3731, 3733, 3735, 3737, 3739, 3741, 3743, 3745, 3747, 3749, 3751, 3753, 3755, 3757, 3759, 3761, 3763, 3765, 3767] (by decide +kernel)

private theorem c23068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 76 → ¬ v t A B 3714 → ¬ v t A B 3716 → ¬ v t A B 3718 → ¬ v t A B 3720 → ¬ v t A B 3722 → ¬ v t A B 3724 → ¬ v t A B 3726 → ¬ v t A B 3728 → ¬ v t A B 3730 → ¬ v t A B 3732 → ¬ v t A B 3734 → ¬ v t A B 3736 → ¬ v t A B 3738 → ¬ v t A B 3740 → ¬ v t A B 3742 → ¬ v t A B 3744 → ¬ v t A B 3746 → ¬ v t A B 3748 → ¬ v t A B 3750 → ¬ v t A B 3752 → ¬ v t A B 3754 → ¬ v t A B 3756 → ¬ v t A B 3758 → ¬ v t A B 3760 → ¬ v t A B 3762 → ¬ v t A B 3764 → ¬ v t A B 3766 → ¬ v t A B 3768 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 0, 2, 3, 3, 3]) pair_3 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 0, 2, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 3714), (16, 3716), (1572864, 3718), (1572880, 3720), (1064960, 3722), (1064976, 3724), (1048576, 3726), (1048592, 3728), (540672, 3730), (540688, 3732), (524288, 3734), (524304, 3736), (16384, 3738), (16400, 3740), (2, 3742), (18, 3744), (1572866, 3746), (1572882, 3748), (1064962, 3750), (1064978, 3752), (1048578, 3754), (1048594, 3756), (540674, 3758), (540690, 3760), (524290, 3762), (524306, 3764), (16386, 3766), (16402, 3768)]
    (RawFast.sound_cons (P := P) aux3714.mpr (RawFast.sound_cons (P := P) aux3716.mpr (RawFast.sound_cons (P := P) aux3718.mpr (RawFast.sound_cons (P := P) aux3720.mpr (RawFast.sound_cons (P := P) aux3722.mpr (RawFast.sound_cons (P := P) aux3724.mpr (RawFast.sound_cons (P := P) aux3726.mpr (RawFast.sound_cons (P := P) aux3728.mpr (RawFast.sound_cons (P := P) aux3730.mpr (RawFast.sound_cons (P := P) aux3732.mpr (RawFast.sound_cons (P := P) aux3734.mpr (RawFast.sound_cons (P := P) aux3736.mpr (RawFast.sound_cons (P := P) aux3738.mpr (RawFast.sound_cons (P := P) aux3740.mpr (RawFast.sound_cons (P := P) aux3742.mpr (RawFast.sound_cons (P := P) aux3744.mpr (RawFast.sound_cons (P := P) aux3746.mpr (RawFast.sound_cons (P := P) aux3748.mpr (RawFast.sound_cons (P := P) aux3750.mpr (RawFast.sound_cons (P := P) aux3752.mpr (RawFast.sound_cons (P := P) aux3754.mpr (RawFast.sound_cons (P := P) aux3756.mpr (RawFast.sound_cons (P := P) aux3758.mpr (RawFast.sound_cons (P := P) aux3760.mpr (RawFast.sound_cons (P := P) aux3762.mpr (RawFast.sound_cons (P := P) aux3764.mpr (RawFast.sound_cons (P := P) aux3766.mpr (RawFast.sound_cons (P := P) aux3768.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [3714, 3716, 3718, 3720, 3722, 3724, 3726, 3728, 3730, 3732, 3734, 3736, 3738, 3740, 3742, 3744, 3746, 3748, 3750, 3752, 3754, 3756, 3758, 3760, 3762, 3764, 3766, 3768] (by decide +kernel)

private theorem c26798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5161 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5161.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5161 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5161.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5161 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5161.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5161 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5161.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5162 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5162.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5162 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5162.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5163 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5163.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5163 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5163.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5163 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5163.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5164 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5164.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5164 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5164.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5165 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5165.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5165 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux5165.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5166 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5166.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5166 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux5166.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5167 → ¬ v t A B 633 → False := by
  intro p deny
  exact deny (aux633.mpr (aux5167.mp p).2)

private theorem c26848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5167 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5167.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5168 → ¬ v t A B 635 → False := by
  intro p deny
  exact deny (aux635.mpr (aux5168.mp p).2)

private theorem c26850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5168 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5168.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5169 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5169.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5169 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux5169.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5170 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5170.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5170 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux5170.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5171 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux5171.mp p).2)

private theorem c26860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5171 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5171.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5172 → ¬ v t A B 639 → False := by
  intro p deny
  exact deny (aux639.mpr (aux5172.mp p).2)

private theorem c26862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5172 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5172.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5173 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5173.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5173 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux5173.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5173 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5173.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5173 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux5173.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5174 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5174.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5174 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux5174.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5175 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5175.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5175 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5175.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5176 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5176.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5176 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux5176.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5177 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5177.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5177 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux5177.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5178 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5178.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5178 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux5178.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5179 → ¬ v t A B 643 → False := by
  intro p deny
  exact deny (aux643.mpr (aux5179.mp p).2)

private theorem c26896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5179 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5179.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5180 → ¬ v t A B 645 → False := by
  intro p deny
  exact deny (aux645.mpr (aux5180.mp p).2)

private theorem c26898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5180 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5180.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5181 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5181.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5181 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux5181.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5181 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5181.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5182 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5182.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5182 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5182.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5183 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5183.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5183 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5183.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5184 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5184.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5184 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5184.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5185 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5185.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5185 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5185.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5186 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5186.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5186 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux5186.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5187 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5187.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5187 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5187.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5188 → ¬ v t A B 117 → False := by
  intro p deny
  have hsw := (aux5188.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5188 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux5188.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5189 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5189.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5189 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux5189.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5189 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5189.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5189 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5189.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5189 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5189.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5190 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5190.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5190 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5190.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5191 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5191.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5191 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5191.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5191 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5191.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5192 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux5192.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5192 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux5192.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5192 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5192.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5193 → ¬ v t A B 607 → False := by
  intro p deny
  exact deny (aux607.mpr (aux5193.mp p).2)

private theorem c26972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5193 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5193.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5194 → ¬ v t A B 609 → False := by
  intro p deny
  exact deny (aux609.mpr (aux5194.mp p).2)

private theorem c26974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5194 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5194.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5195 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux5195.mp p).2)

private theorem c26976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5196 → ¬ v t A B 657 → False := by
  intro p deny
  exact deny (aux657.mpr (aux5196.mp p).2)

private theorem c26977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5197 → ¬ v t A B 611 → False := by
  intro p deny
  exact deny (aux611.mpr (aux5197.mp p).2)

private theorem c26978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5197 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5197.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5198 → ¬ v t A B 613 → False := by
  intro p deny
  exact deny (aux613.mpr (aux5198.mp p).2)

private theorem c26980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5198 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5198.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5199 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux5199.mp p).2)

private theorem c26982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5200 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux5200.mp p).2)

private theorem c26984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5201 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5201.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5201 → ¬ v t A B 4 → False := by
  intro p deny
  have hsw := (aux5201.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 3, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5201 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5201.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5202 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux5202.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5202 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5202.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5203 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux5203.mp p).2)

private theorem c26992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5203 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5203.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5204 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux5204.mp p).2)

private theorem c26994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5204 → ¬ v t A B 87 → False := by
  intro p deny
  have hsw := (aux5204.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 25 87 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5205 → ¬ v t A B 619 → False := by
  intro p deny
  exact deny (aux619.mpr (aux5205.mp p).2)

private theorem c26996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5205 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5205.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5206 → ¬ v t A B 621 → False := by
  intro p deny
  exact deny (aux621.mpr (aux5206.mp p).2)

private theorem c26998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5206 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5206.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c26999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5207 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux5207.mp p).2)

private theorem c27000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5208 → ¬ v t A B 669 → False := by
  intro p deny
  exact deny (aux669.mpr (aux5208.mp p).2)

private theorem c27002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5209 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5209.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5209 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5209.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5210 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5210.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5210 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5210.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5211 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux5211.mp p).2)

private theorem c27010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5211 → ¬ v t A B 25 → False := by
  intro p deny
  have hsw := (aux5211.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5212 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux5212.mp p).2)

private theorem c27012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5212 → ¬ v t A B 86 → False := by
  intro p deny
  have hsw := (aux5212.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 24 86 [0, 1, 2, 1, 3, 4, 3] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5213 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5213.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5213 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5213.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5214 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux5214.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5214 → ¬ v t A B 62 → False := by
  intro p deny
  have hsw := (aux5214.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 0 62 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5215 → ¬ v t A B 675 → False := by
  intro p deny
  exact deny (aux675.mpr (aux5215.mp p).2)

private theorem c27022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5215 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5215.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5216 → ¬ v t A B 677 → False := by
  intro p deny
  exact deny (aux677.mpr (aux5216.mp p).2)

private theorem c27024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5216 → ¬ v t A B 84 → False := by
  intro p deny
  have hsw := (aux5216.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 22 84 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_4 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 3, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c27025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 22 → ¬ v t A B 5161 → ¬ v t A B 5163 → ¬ v t A B 5165 → ¬ v t A B 5167 → ¬ v t A B 5169 → ¬ v t A B 5171 → ¬ v t A B 5173 → ¬ v t A B 5175 → ¬ v t A B 5177 → ¬ v t A B 5179 → ¬ v t A B 5181 → ¬ v t A B 5183 → ¬ v t A B 5185 → ¬ v t A B 5187 → ¬ v t A B 5189 → ¬ v t A B 5191 → ¬ v t A B 5193 → ¬ v t A B 5195 → ¬ v t A B 5197 → ¬ v t A B 5199 → ¬ v t A B 5201 → ¬ v t A B 5203 → ¬ v t A B 5205 → ¬ v t A B 5207 → ¬ v t A B 5209 → ¬ v t A B 5211 → ¬ v t A B 5213 → ¬ v t A B 5215 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 5161), (2, 5163), (1572864, 5165), (1572866, 5167), (1064960, 5169), (1064962, 5171), (1048576, 5173), (1048578, 5175), (540672, 5177), (540674, 5179), (524288, 5181), (524290, 5183), (16384, 5185), (16386, 5187), (16, 5189), (18, 5191), (1572880, 5193), (1572882, 5195), (1064976, 5197), (1064978, 5199), (1048592, 5201), (1048594, 5203), (540688, 5205), (540690, 5207), (524304, 5209), (524306, 5211), (16400, 5213), (16402, 5215)]
    (RawFast.sound_cons (P := P) aux5161.mpr (RawFast.sound_cons (P := P) aux5163.mpr (RawFast.sound_cons (P := P) aux5165.mpr (RawFast.sound_cons (P := P) aux5167.mpr (RawFast.sound_cons (P := P) aux5169.mpr (RawFast.sound_cons (P := P) aux5171.mpr (RawFast.sound_cons (P := P) aux5173.mpr (RawFast.sound_cons (P := P) aux5175.mpr (RawFast.sound_cons (P := P) aux5177.mpr (RawFast.sound_cons (P := P) aux5179.mpr (RawFast.sound_cons (P := P) aux5181.mpr (RawFast.sound_cons (P := P) aux5183.mpr (RawFast.sound_cons (P := P) aux5185.mpr (RawFast.sound_cons (P := P) aux5187.mpr (RawFast.sound_cons (P := P) aux5189.mpr (RawFast.sound_cons (P := P) aux5191.mpr (RawFast.sound_cons (P := P) aux5193.mpr (RawFast.sound_cons (P := P) aux5195.mpr (RawFast.sound_cons (P := P) aux5197.mpr (RawFast.sound_cons (P := P) aux5199.mpr (RawFast.sound_cons (P := P) aux5201.mpr (RawFast.sound_cons (P := P) aux5203.mpr (RawFast.sound_cons (P := P) aux5205.mpr (RawFast.sound_cons (P := P) aux5207.mpr (RawFast.sound_cons (P := P) aux5209.mpr (RawFast.sound_cons (P := P) aux5211.mpr (RawFast.sound_cons (P := P) aux5213.mpr (RawFast.sound_cons (P := P) aux5215.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [5161, 5163, 5165, 5167, 5169, 5171, 5173, 5175, 5177, 5179, 5181, 5183, 5185, 5187, 5189, 5191, 5193, 5195, 5197, 5199, 5201, 5203, 5205, 5207, 5209, 5211, 5213, 5215] (by decide +kernel)

private theorem c27026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 83 → ¬ v t A B 5162 → ¬ v t A B 5164 → ¬ v t A B 5166 → ¬ v t A B 5168 → ¬ v t A B 5170 → ¬ v t A B 5172 → ¬ v t A B 5174 → ¬ v t A B 5176 → ¬ v t A B 5178 → ¬ v t A B 5180 → ¬ v t A B 5182 → ¬ v t A B 5184 → ¬ v t A B 5186 → ¬ v t A B 5188 → ¬ v t A B 5190 → ¬ v t A B 5192 → ¬ v t A B 5194 → ¬ v t A B 5196 → ¬ v t A B 5198 → ¬ v t A B 5200 → ¬ v t A B 5202 → ¬ v t A B 5204 → ¬ v t A B 5206 → ¬ v t A B 5208 → ¬ v t A B 5210 → ¬ v t A B 5212 → ¬ v t A B 5214 → ¬ v t A B 5216 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 3, 3, 3]) pair_4 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 3, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 5162), (2, 5164), (1572864, 5166), (1572866, 5168), (1064960, 5170), (1064962, 5172), (1048576, 5174), (1048578, 5176), (540672, 5178), (540674, 5180), (524288, 5182), (524290, 5184), (16384, 5186), (16386, 5188), (16, 5190), (18, 5192), (1572880, 5194), (1572882, 5196), (1064976, 5198), (1064978, 5200), (1048592, 5202), (1048594, 5204), (540688, 5206), (540690, 5208), (524304, 5210), (524306, 5212), (16400, 5214), (16402, 5216)]
    (RawFast.sound_cons (P := P) aux5162.mpr (RawFast.sound_cons (P := P) aux5164.mpr (RawFast.sound_cons (P := P) aux5166.mpr (RawFast.sound_cons (P := P) aux5168.mpr (RawFast.sound_cons (P := P) aux5170.mpr (RawFast.sound_cons (P := P) aux5172.mpr (RawFast.sound_cons (P := P) aux5174.mpr (RawFast.sound_cons (P := P) aux5176.mpr (RawFast.sound_cons (P := P) aux5178.mpr (RawFast.sound_cons (P := P) aux5180.mpr (RawFast.sound_cons (P := P) aux5182.mpr (RawFast.sound_cons (P := P) aux5184.mpr (RawFast.sound_cons (P := P) aux5186.mpr (RawFast.sound_cons (P := P) aux5188.mpr (RawFast.sound_cons (P := P) aux5190.mpr (RawFast.sound_cons (P := P) aux5192.mpr (RawFast.sound_cons (P := P) aux5194.mpr (RawFast.sound_cons (P := P) aux5196.mpr (RawFast.sound_cons (P := P) aux5198.mpr (RawFast.sound_cons (P := P) aux5200.mpr (RawFast.sound_cons (P := P) aux5202.mpr (RawFast.sound_cons (P := P) aux5204.mpr (RawFast.sound_cons (P := P) aux5206.mpr (RawFast.sound_cons (P := P) aux5208.mpr (RawFast.sound_cons (P := P) aux5210.mpr (RawFast.sound_cons (P := P) aux5212.mpr (RawFast.sound_cons (P := P) aux5214.mpr (RawFast.sound_cons (P := P) aux5216.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [5162, 5164, 5166, 5168, 5170, 5172, 5174, 5176, 5178, 5180, 5182, 5184, 5186, 5188, 5190, 5192, 5194, 5196, 5198, 5200, 5202, 5204, 5206, 5208, 5210, 5212, 5214, 5216] (by decide +kernel)

private theorem c28275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5741 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5741 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5741 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5741.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5743 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5743.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5745 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5745.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5747 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5747.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5747 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5747.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5749 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5749.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5751 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5751.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5751 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5751.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5753 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5753.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5755 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5755 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5755 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5755.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5757 → ¬ v t A B 633 → False := by
  intro p deny
  exact deny (aux633.mpr (aux5757.mp p).2)

private theorem c28395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5759 → ¬ v t A B 637 → False := by
  intro p deny
  exact deny (aux637.mpr (aux5759.mp p).2)

private theorem c28402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5761 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5761.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5763 → ¬ v t A B 643 → False := by
  intro p deny
  exact deny (aux643.mpr (aux5763.mp p).2)

private theorem c28413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5765 → ¬ v t A B 56 → False := by
  intro p deny
  have hsw := (aux5765.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5765 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5765.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5767 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5767.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5769 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5769.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5769 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5769.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5769 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5769.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5771 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5771.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5773 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5773.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5775 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5775.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5775 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5775.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5777 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5777.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5779 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5779.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5779 → ¬ v t A B 1 → False := by
  intro p deny
  have hsw := (aux5779.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 2, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5781 → ¬ v t A B 3 → False := by
  intro p deny
  have hsw := (aux5781.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 3, 2] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5783 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5783.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5785 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux5785.mp p).2)

private theorem c28489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5787 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux5787.mp p).2)

private theorem c28491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5789 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux5789.mp p).2)

private theorem c28492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5789 → ¬ v t A B 23 → False := by
  intro p deny
  have hsw := (aux5789.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 22 23 [0, 1, 2, 1, 3, 3, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 5791 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux5791.mp p).2)

private theorem c28498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5793 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux5793.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 5795 → ¬ v t A B 26 → False := by
  intro p deny
  have hsw := (aux5795.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 25 26 [0, 1, 2, 1, 3, 4, 4] (fun i => Paired.flip pair_5 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 3, 4, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c28505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 25 → ¬ v t A B 5741 → ¬ v t A B 5743 → ¬ v t A B 5745 → ¬ v t A B 5747 → ¬ v t A B 5749 → ¬ v t A B 5751 → ¬ v t A B 5753 → ¬ v t A B 5755 → ¬ v t A B 5757 → ¬ v t A B 5759 → ¬ v t A B 5761 → ¬ v t A B 5763 → ¬ v t A B 5765 → ¬ v t A B 5767 → ¬ v t A B 5769 → ¬ v t A B 5771 → ¬ v t A B 5773 → ¬ v t A B 5775 → ¬ v t A B 5777 → ¬ v t A B 5779 → ¬ v t A B 5781 → ¬ v t A B 5783 → ¬ v t A B 5785 → ¬ v t A B 5787 → ¬ v t A B 5789 → ¬ v t A B 5791 → ¬ v t A B 5793 → ¬ v t A B 5795 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 3, 4, 3]) pair_5 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 24 25 [0, 1, 2, 1, 3, 4, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 3, 4, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 5741), (1572864, 5743), (1064960, 5745), (1048576, 5747), (540672, 5749), (524288, 5751), (16384, 5753), (2, 5755), (1572866, 5757), (1064962, 5759), (1048578, 5761), (540674, 5763), (524290, 5765), (16386, 5767), (16, 5769), (1572880, 5771), (1064976, 5773), (1048592, 5775), (540688, 5777), (524304, 5779), (16400, 5781), (18, 5783), (1572882, 5785), (1064978, 5787), (1048594, 5789), (540690, 5791), (524306, 5793), (16402, 5795)]
    (RawFast.sound_cons (P := P) aux5741.mpr (RawFast.sound_cons (P := P) aux5743.mpr (RawFast.sound_cons (P := P) aux5745.mpr (RawFast.sound_cons (P := P) aux5747.mpr (RawFast.sound_cons (P := P) aux5749.mpr (RawFast.sound_cons (P := P) aux5751.mpr (RawFast.sound_cons (P := P) aux5753.mpr (RawFast.sound_cons (P := P) aux5755.mpr (RawFast.sound_cons (P := P) aux5757.mpr (RawFast.sound_cons (P := P) aux5759.mpr (RawFast.sound_cons (P := P) aux5761.mpr (RawFast.sound_cons (P := P) aux5763.mpr (RawFast.sound_cons (P := P) aux5765.mpr (RawFast.sound_cons (P := P) aux5767.mpr (RawFast.sound_cons (P := P) aux5769.mpr (RawFast.sound_cons (P := P) aux5771.mpr (RawFast.sound_cons (P := P) aux5773.mpr (RawFast.sound_cons (P := P) aux5775.mpr (RawFast.sound_cons (P := P) aux5777.mpr (RawFast.sound_cons (P := P) aux5779.mpr (RawFast.sound_cons (P := P) aux5781.mpr (RawFast.sound_cons (P := P) aux5783.mpr (RawFast.sound_cons (P := P) aux5785.mpr (RawFast.sound_cons (P := P) aux5787.mpr (RawFast.sound_cons (P := P) aux5789.mpr (RawFast.sound_cons (P := P) aux5791.mpr (RawFast.sound_cons (P := P) aux5793.mpr (RawFast.sound_cons (P := P) aux5795.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [5741, 5743, 5745, 5747, 5749, 5751, 5753, 5755, 5757, 5759, 5761, 5763, 5765, 5767, 5769, 5771, 5773, 5775, 5777, 5779, 5781, 5783, 5785, 5787, 5789, 5791, 5793, 5795] (by decide +kernel)

private theorem c50394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13873 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13873.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13874 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13874.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13875 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux13875.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13876 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13876.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13877 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13877.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13878 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13878.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13879 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux13879.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13880 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13880.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13881 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13881.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13882 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13882.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13883 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux13883.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13884 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13884.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13885 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13885.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13886 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13886.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13887 → ¬ v t A B 655 → False := by
  intro p deny
  exact deny (aux655.mpr (aux13887.mp p).2)

private theorem c50470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13888 → ¬ v t A B 657 → False := by
  intro p deny
  exact deny (aux657.mpr (aux13888.mp p).2)

private theorem c50472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13889 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13889.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13890 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13890.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13891 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux13891.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13892 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13892.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13893 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13893.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13894 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13894.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13895 → ¬ v t A B 659 → False := by
  intro p deny
  exact deny (aux659.mpr (aux13895.mp p).2)

private theorem c50488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13896 → ¬ v t A B 661 → False := by
  intro p deny
  exact deny (aux661.mpr (aux13896.mp p).2)

private theorem c50494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13897 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13897.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13898 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13898.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13899 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux13899.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13900 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13900.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13901 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13901.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13902 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13902.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13903 → ¬ v t A B 663 → False := by
  intro p deny
  exact deny (aux663.mpr (aux13903.mp p).2)

private theorem c50523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13904 → ¬ v t A B 665 → False := by
  intro p deny
  exact deny (aux665.mpr (aux13904.mp p).2)

private theorem c50526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13905 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13905.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13906 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13906.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13907 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux13907.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13908 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13908.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13909 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13909.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13910 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13910.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13911 → ¬ v t A B 667 → False := by
  intro p deny
  exact deny (aux667.mpr (aux13911.mp p).2)

private theorem c50542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13912 → ¬ v t A B 669 → False := by
  intro p deny
  exact deny (aux669.mpr (aux13912.mp p).2)

private theorem c50548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13913 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13913.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13914 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13914.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13915 → ¬ v t A B 15 → False := by
  intro p deny
  have hsw := (aux13915.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13916 → ¬ v t A B 76 → False := by
  intro p deny
  have hsw := (aux13916.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 14 76 [0, 1, 0, 2, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13917 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13917.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13918 → ¬ v t A B 83 → False := by
  intro p deny
  have hsw := (aux13918.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 21 83 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13919 → ¬ v t A B 671 → False := by
  intro p deny
  exact deny (aux671.mpr (aux13919.mp p).2)

private theorem c50577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 13920 → ¬ v t A B 673 → False := by
  intro p deny
  exact deny (aux673.mpr (aux13920.mp p).2)

private theorem c50584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13921 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13921.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13922 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13922.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13923 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux13923.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13924 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13924.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13925 → ¬ v t A B 22 → False := by
  intro p deny
  have hsw := (aux13925.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 21 22 [0, 1, 2, 1, 3, 3, 3] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13926 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13926.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13927 → ¬ v t A B 57 → False := by
  intro p deny
  have hsw := (aux13927.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 56 57 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 13928 → ¬ v t A B 118 → False := by
  intro p deny
  have hsw := (aux13928.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 56 118 [0, 1, 2, 3, 4, 4, 5] (fun i => Paired.flip pair_6 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 3, 4, 4, 4] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c50615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 56 → ¬ v t A B 13873 → ¬ v t A B 13875 → ¬ v t A B 13877 → ¬ v t A B 13879 → ¬ v t A B 13881 → ¬ v t A B 13883 → ¬ v t A B 13885 → ¬ v t A B 13887 → ¬ v t A B 13889 → ¬ v t A B 13891 → ¬ v t A B 13893 → ¬ v t A B 13895 → ¬ v t A B 13897 → ¬ v t A B 13899 → ¬ v t A B 13901 → ¬ v t A B 13903 → ¬ v t A B 13905 → ¬ v t A B 13907 → ¬ v t A B 13909 → ¬ v t A B 13911 → ¬ v t A B 13913 → ¬ v t A B 13915 → ¬ v t A B 13917 → ¬ v t A B 13919 → ¬ v t A B 13921 → ¬ v t A B 13923 → ¬ v t A B 13925 → ¬ v t A B 13927 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 55 56 [0, 1, 2, 3, 4, 4, 4] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 4, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 13873), (16, 13875), (2, 13877), (18, 13879), (1572864, 13881), (1572880, 13883), (1572866, 13885), (1572882, 13887), (1064960, 13889), (1064976, 13891), (1064962, 13893), (1064978, 13895), (1048576, 13897), (1048592, 13899), (1048578, 13901), (1048594, 13903), (540672, 13905), (540688, 13907), (540674, 13909), (540690, 13911), (524288, 13913), (524304, 13915), (524290, 13917), (524306, 13919), (16384, 13921), (16400, 13923), (16386, 13925), (16402, 13927)]
    (RawFast.sound_cons (P := P) aux13873.mpr (RawFast.sound_cons (P := P) aux13875.mpr (RawFast.sound_cons (P := P) aux13877.mpr (RawFast.sound_cons (P := P) aux13879.mpr (RawFast.sound_cons (P := P) aux13881.mpr (RawFast.sound_cons (P := P) aux13883.mpr (RawFast.sound_cons (P := P) aux13885.mpr (RawFast.sound_cons (P := P) aux13887.mpr (RawFast.sound_cons (P := P) aux13889.mpr (RawFast.sound_cons (P := P) aux13891.mpr (RawFast.sound_cons (P := P) aux13893.mpr (RawFast.sound_cons (P := P) aux13895.mpr (RawFast.sound_cons (P := P) aux13897.mpr (RawFast.sound_cons (P := P) aux13899.mpr (RawFast.sound_cons (P := P) aux13901.mpr (RawFast.sound_cons (P := P) aux13903.mpr (RawFast.sound_cons (P := P) aux13905.mpr (RawFast.sound_cons (P := P) aux13907.mpr (RawFast.sound_cons (P := P) aux13909.mpr (RawFast.sound_cons (P := P) aux13911.mpr (RawFast.sound_cons (P := P) aux13913.mpr (RawFast.sound_cons (P := P) aux13915.mpr (RawFast.sound_cons (P := P) aux13917.mpr (RawFast.sound_cons (P := P) aux13919.mpr (RawFast.sound_cons (P := P) aux13921.mpr (RawFast.sound_cons (P := P) aux13923.mpr (RawFast.sound_cons (P := P) aux13925.mpr (RawFast.sound_cons (P := P) aux13927.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [13873, 13875, 13877, 13879, 13881, 13883, 13885, 13887, 13889, 13891, 13893, 13895, 13897, 13899, 13901, 13903, 13905, 13907, 13909, 13911, 13913, 13915, 13917, 13919, 13921, 13923, 13925, 13927] (by decide +kernel)

private theorem c50616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 112461) : v t A B 117 → ¬ v t A B 13874 → ¬ v t A B 13876 → ¬ v t A B 13878 → ¬ v t A B 13880 → ¬ v t A B 13882 → ¬ v t A B 13884 → ¬ v t A B 13886 → ¬ v t A B 13888 → ¬ v t A B 13890 → ¬ v t A B 13892 → ¬ v t A B 13894 → ¬ v t A B 13896 → ¬ v t A B 13898 → ¬ v t A B 13900 → ¬ v t A B 13902 → ¬ v t A B 13904 → ¬ v t A B 13906 → ¬ v t A B 13908 → ¬ v t A B 13910 → ¬ v t A B 13912 → ¬ v t A B 13914 → ¬ v t A B 13916 → ¬ v t A B 13918 → ¬ v t A B 13920 → ¬ v t A B 13922 → ¬ v t A B 13924 → ¬ v t A B 13926 → ¬ v t A B 13928 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_6 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 55 117 [0, 1, 2, 3, 4, 4, 4] (blocks (IndexBasic.read [0, 1, 2, 3, 4, 4, 4])) (by decide) rfl rfl rfl).mp p)
    [(0, 13874), (16, 13876), (2, 13878), (18, 13880), (1572864, 13882), (1572880, 13884), (1572866, 13886), (1572882, 13888), (1064960, 13890), (1064976, 13892), (1064962, 13894), (1064978, 13896), (1048576, 13898), (1048592, 13900), (1048578, 13902), (1048594, 13904), (540672, 13906), (540688, 13908), (540674, 13910), (540690, 13912), (524288, 13914), (524304, 13916), (524290, 13918), (524306, 13920), (16384, 13922), (16400, 13924), (16386, 13926), (16402, 13928)]
    (RawFast.sound_cons (P := P) aux13874.mpr (RawFast.sound_cons (P := P) aux13876.mpr (RawFast.sound_cons (P := P) aux13878.mpr (RawFast.sound_cons (P := P) aux13880.mpr (RawFast.sound_cons (P := P) aux13882.mpr (RawFast.sound_cons (P := P) aux13884.mpr (RawFast.sound_cons (P := P) aux13886.mpr (RawFast.sound_cons (P := P) aux13888.mpr (RawFast.sound_cons (P := P) aux13890.mpr (RawFast.sound_cons (P := P) aux13892.mpr (RawFast.sound_cons (P := P) aux13894.mpr (RawFast.sound_cons (P := P) aux13896.mpr (RawFast.sound_cons (P := P) aux13898.mpr (RawFast.sound_cons (P := P) aux13900.mpr (RawFast.sound_cons (P := P) aux13902.mpr (RawFast.sound_cons (P := P) aux13904.mpr (RawFast.sound_cons (P := P) aux13906.mpr (RawFast.sound_cons (P := P) aux13908.mpr (RawFast.sound_cons (P := P) aux13910.mpr (RawFast.sound_cons (P := P) aux13912.mpr (RawFast.sound_cons (P := P) aux13914.mpr (RawFast.sound_cons (P := P) aux13916.mpr (RawFast.sound_cons (P := P) aux13918.mpr (RawFast.sound_cons (P := P) aux13920.mpr (RawFast.sound_cons (P := P) aux13922.mpr (RawFast.sound_cons (P := P) aux13924.mpr (RawFast.sound_cons (P := P) aux13926.mpr (RawFast.sound_cons (P := P) aux13928.mpr (RawFast.sound_nil (P := P))))))))))))))))))))))))))))))
    [13874, 13876, 13878, 13880, 13882, 13884, 13886, 13888, 13890, 13892, 13894, 13896, 13898, 13900, 13902, 13904, 13906, 13908, 13910, 13912, 13914, 13916, 13918, 13920, 13922, 13924, 13926, 13928] (by decide +kernel)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 112461 i j = true) : False := by
  have agree : Realizes G t 112461 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 112461 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R112461.unsat (v t A B) (show R112461.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c20 h, c41 h⟩, ⟨no 1 (by decide), no 2 (by decide)⟩⟩, ⟨⟨no 3 (by decide), no 4 (by decide)⟩, ⟨no 8 (by decide), no 11 (by decide)⟩⟩⟩, ⟨⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 17 (by decide), no 18 (by decide)⟩⟩, ⟨⟨no 21 (by decide), no 22 (by decide)⟩, ⟨no 24 (by decide), no 25 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 29 (by decide), no 32 (by decide)⟩, ⟨no 36 (by decide), no 43 (by decide)⟩⟩, ⟨⟨no 55 (by decide), no 56 (by decide)⟩, ⟨c169 h, c170 h⟩⟩⟩, ⟨⟨⟨c193 h, c194 h⟩, ⟨row301 h.agree (rest t A B), row302 h.agree (rest t A B)⟩⟩, ⟨⟨row303 h.agree (rest t A B), row304 h.agree (rest t A B)⟩, ⟨row305 h.agree (rest t A B), row367 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row399 h.agree (rest t A B), row400 h.agree (rest t A B)⟩, ⟨row459 h.agree (rest t A B), row460 h.agree (rest t A B)⟩⟩, ⟨⟨row463 h.agree (rest t A B), row464 h.agree (rest t A B)⟩, ⟨row465 h.agree (rest t A B), row521 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row522 h.agree (rest t A B), row573 h.agree (rest t A B)⟩, ⟨row574 h.agree (rest t A B), row631 h.agree (rest t A B)⟩⟩, ⟨⟨row632 h.agree (rest t A B), row635 h.agree (rest t A B)⟩, ⟨row636 h.agree (rest t A B), row637 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row735 h.agree (rest t A B), row763 h.agree (rest t A B)⟩, ⟨row764 h.agree (rest t A B), row801 h.agree (rest t A B)⟩⟩, ⟨⟨row802 h.agree (rest t A B), row803 h.agree (rest t A B)⟩, ⟨row804 h.agree (rest t A B), row805 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row855 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row856 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row859 h.agree (rest t A B), row860 h.agree (rest t A B)⟩⟩, ⟨⟨row869 h.agree (rest t A B), row870 h.agree (rest t A B)⟩, ⟨row917 h.agree (rest t A B), row921 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row923 h.agree (rest t A B), row924 h.agree (rest t A B)⟩, ⟨row925 h.agree (rest t A B), row926 h.agree (rest t A B)⟩⟩, ⟨⟨row951 h.agree (rest t A B), row1007 h.agree (rest t A B)⟩, ⟨row1012 h.agree (rest t A B), row1013 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1014 h.agree (rest t A B), row1017 h.agree (rest t A B)⟩, ⟨row1018 h.agree (rest t A B), row1037 h.agree (rest t A B)⟩⟩, ⟨⟨row1038 h.agree (rest t A B), row1057 h.agree (rest t A B)⟩, ⟨row1058 h.agree (rest t A B), row1077 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1078 h.agree (rest t A B), row1079 h.agree (rest t A B)⟩, ⟨row1080 h.agree (rest t A B), row1081 h.agree (rest t A B)⟩⟩, ⟨⟨row1082 h.agree (rest t A B), row1083 h.agree (rest t A B)⟩, ⟨row1084 h.agree (rest t A B), row1093 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1094 h.agree (rest t A B), row1139 h.agree (rest t A B)⟩, ⟨row1140 h.agree (rest t A B), row1141 h.agree (rest t A B)⟩⟩, ⟨⟨row1142 h.agree (rest t A B), row1144 h.agree (rest t A B)⟩, ⟨row1146 h.agree (rest t A B), row1147 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1148 h.agree (rest t A B), row1158 h.agree (rest t A B)⟩, ⟨row1221 h.agree (rest t A B), row1226 h.agree (rest t A B)⟩⟩, ⟨⟨row1227 h.agree (rest t A B), row1228 h.agree (rest t A B)⟩, ⟨row1231 h.agree (rest t A B), row1232 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1244 h.agree (rest t A B), row1255 h.agree (rest t A B)⟩, ⟨row1268 h.agree (rest t A B), row1299 h.agree (rest t A B)⟩⟩, ⟨⟨row1300 h.agree (rest t A B), row1335 h.agree (rest t A B)⟩, ⟨row1339 h.agree (rest t A B), row1341 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1342 h.agree (rest t A B), row1343 h.agree (rest t A B)⟩, ⟨row1344 h.agree (rest t A B), row1399 h.agree (rest t A B)⟩⟩, ⟨⟨row1400 h.agree (rest t A B), row1409 h.agree (rest t A B)⟩, ⟨row1410 h.agree (rest t A B), row1451 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1452 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1983 h.agree (rest t A B)⟩, ⟨row1984 h.agree (rest t A B), row1993 h.agree (rest t A B)⟩⟩, ⟨⟨row1994 h.agree (rest t A B), row2042 h.agree (rest t A B)⟩, ⟨row2045 h.agree (rest t A B), row2046 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2049 h.agree (rest t A B), row2050 h.agree (rest t A B)⟩, ⟨row2131 h.agree (rest t A B), row2135 h.agree (rest t A B)⟩⟩, ⟨⟨row2136 h.agree (rest t A B), row2142 h.agree (rest t A B)⟩, ⟨row2162 h.agree (rest t A B), row2181 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2182 h.agree (rest t A B), row2201 h.agree (rest t A B)⟩, ⟨row2202 h.agree (rest t A B), row2204 h.agree (rest t A B)⟩⟩, ⟨⟨row2205 h.agree (rest t A B), row2206 h.agree (rest t A B)⟩, ⟨row2208 h.agree (rest t A B), row2217 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2218 h.agree (rest t A B), row2263 h.agree (rest t A B)⟩, ⟨row2264 h.agree (rest t A B), row2265 h.agree (rest t A B)⟩⟩, ⟨⟨row2266 h.agree (rest t A B), row2268 h.agree (rest t A B)⟩, ⟨row2269 h.agree (rest t A B), row2270 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2272 h.agree (rest t A B), row2282 h.agree (rest t A B)⟩, ⟨row2284 h.agree (rest t A B), row2345 h.agree (rest t A B)⟩⟩, ⟨⟨row2349 h.agree (rest t A B), row2350 h.agree (rest t A B)⟩, ⟨row2355 h.agree (rest t A B), row2356 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2367 h.agree (rest t A B), row2368 h.agree (rest t A B)⟩, ⟨row2380 h.agree (rest t A B), row2392 h.agree (rest t A B)⟩⟩, ⟨⟨row2424 h.agree (rest t A B), row2460 h.agree (rest t A B)⟩, ⟨row2463 h.agree (rest t A B), row2464 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2467 h.agree (rest t A B), row2468 h.agree (rest t A B)⟩, ⟨row2523 h.agree (rest t A B), row2524 h.agree (rest t A B)⟩⟩, ⟨⟨row2533 h.agree (rest t A B), row2534 h.agree (rest t A B)⟩, ⟨row2575 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2576 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3110 h.agree (rest t A B), row3111 h.agree (rest t A B)⟩, ⟨row3112 h.agree (rest t A B), row3115 h.agree (rest t A B)⟩⟩, ⟨⟨row3136 h.agree (rest t A B), row3171 h.agree (rest t A B)⟩, ⟨row3172 h.agree (rest t A B), row3173 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3174 h.agree (rest t A B), row3190 h.agree (rest t A B)⟩, ⟨row3235 h.agree (rest t A B), row3236 h.agree (rest t A B)⟩⟩, ⟨⟨row3303 h.agree (rest t A B), row3304 h.agree (rest t A B)⟩, ⟨row3319 h.agree (rest t A B), row3387 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3388 h.agree (rest t A B), row3403 h.agree (rest t A B)⟩, ⟨row3455 h.agree (rest t A B), row3456 h.agree (rest t A B)⟩⟩, ⟨⟨row3537 h.agree (rest t A B), row3538 h.agree (rest t A B)⟩, ⟨row3541 h.agree (rest t A B), row3542 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3558 h.agree (rest t A B), row3616 h.agree (rest t A B)⟩, ⟨row3617 h.agree (rest t A B), row3618 h.agree (rest t A B)⟩⟩, ⟨⟨row3621 h.agree (rest t A B), row3634 h.agree (rest t A B)⟩, ⟨row3658 h.agree (rest t A B), row3713 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩, ⟨⟨⟨⟨row3714 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c13511 h⟩, ⟨c13512 h, c13514 h⟩⟩, ⟨⟨c13515 h, c13516 h⟩, ⟨c13518 h, c13519 h⟩⟩⟩, ⟨⟨⟨c13521 h, c13523⟩, ⟨c13531 h, c13534⟩⟩, ⟨⟨c13542 h, c13546 h⟩, ⟨c13549 h, c13550 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c13623 h, c13628 h⟩, ⟨c13633 h, c13668 h⟩⟩, ⟨⟨c13673 h, c13864 h⟩, ⟨c13874 h, c13876 h⟩⟩⟩, ⟨⟨⟨c13878 h, c13884 h⟩, ⟨c13894 h, c13896 h⟩⟩, ⟨⟨c13920 h, c13930 h⟩, ⟨c13932 h, c13988 h⟩⟩⟩⟩, ⟨⟨⟨⟨c13989 h, c13998 h⟩, ⟨c13999 h, c14008 h⟩⟩, ⟨⟨c14009 h, c14018 h⟩, ⟨c14019 h, c14036 h⟩⟩⟩, ⟨⟨⟨c14037 h, c14046 h⟩, ⟨c14047 h, c14088 h⟩⟩, ⟨⟨c14089 h, c14090 h⟩, ⟨c14092 h, c14096 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c14097 h, c14105 h⟩, ⟨c14106 h, c14107 h⟩⟩, ⟨⟨c14108 h, c14109 h⟩, ⟨c14110 h, c14113 h⟩⟩⟩, ⟨⟨⟨c14114 h, c14122 h⟩, ⟨c14123 h, c14124 h⟩⟩, ⟨⟨c14126 h, c14139 h⟩, ⟨c14140 h, c14141 h⟩⟩⟩⟩, ⟨⟨⟨⟨c14142 h, c14143 h⟩, ⟨c14144 h, c14156 h⟩⟩, ⟨⟨c14157 h, c14166 h⟩, ⟨c14167 h, c14176 h⟩⟩⟩, ⟨⟨⟨c14177 h, c14178 h⟩, ⟨c14180 h, c14181 h⟩⟩, ⟨⟨c14193 h, c14194 h⟩, ⟨c14195 h, c14196 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c14197 h, c14198 h⟩, ⟨c14210 h, c14211 h⟩⟩, ⟨⟨c14220 h, c14221 h⟩, ⟨c14230 h, c14240 h⟩⟩⟩, ⟨⟨⟨c14244 h, c14363 h⟩, ⟨c14365 h, c14366 h⟩⟩, ⟨⟨c14367 h, c14371 h⟩, ⟨c14372 h, c14379 h⟩⟩⟩⟩, ⟨⟨⟨⟨c14381 h, c14382 h⟩, ⟨c14385 h, c14387 h⟩⟩, ⟨⟨c14389 h, c14392 h⟩, ⟨c14393 h, c14394 h⟩⟩⟩, ⟨⟨⟨c14396 h, c14397 h⟩, ⟨c14398 h, c14400 h⟩⟩, ⟨⟨c14401 h, c14402 h⟩, ⟨c14404 h, c14405 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c14406 h, c14408 h⟩, ⟨c14410 h, c14411 h⟩⟩, ⟨⟨c14412 h, c14414 h⟩, ⟨c14416 h, c14418 h⟩⟩⟩, ⟨⟨⟨c14419 h, c14420 h⟩, ⟨c14422 h, c14424 h⟩⟩, ⟨⟨c14425 h, c14426 h⟩, ⟨c14428 h, c14429 h⟩⟩⟩⟩, ⟨⟨⟨⟨c14430 h, c14434 h⟩, ⟨c14435 h, c14437 h⟩⟩, ⟨⟨c14438 h, c14442 h⟩, ⟨c14443 h, c14445 h⟩⟩⟩, ⟨⟨⟨c14446 h, c14449 h⟩, ⟨c14450 h, c14451 h⟩⟩, ⟨⟨c14452 h, c14453 h⟩, ⟨c14457 h, c14458 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c14459 h, c14460 h⟩, ⟨c14461 h, c14465 h⟩⟩, ⟨⟨c14466 h, c14467 h⟩, ⟨c14468 h, c14469 h⟩⟩⟩, ⟨⟨⟨c14470 h, c14473 h⟩, ⟨c14474 h, c14477 h⟩⟩, ⟨⟨c14478 h, c14479⟩, ⟨c14480 h, c14481⟩⟩⟩⟩, ⟨⟨⟨⟨c14482 h, c14483⟩, ⟨c14484 h, c14485⟩⟩, ⟨⟨c14486 h, c14488 h⟩, ⟨c14489 h, c14490 h⟩⟩⟩, ⟨⟨⟨c14492 h, c14493 h⟩, ⟨c14494 h, c14495⟩⟩, ⟨⟨c14496 h, c14497⟩, ⟨c14498 h, c14500 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c14501 h, c14502 h⟩, ⟨c14504 h, c14505 h⟩⟩, ⟨⟨c14506 h, c14508 h⟩, ⟨c14509 h, c14510 h⟩⟩⟩, ⟨⟨⟨c14512 h, c14513 h⟩, ⟨c14514 h, c14519 h⟩⟩, ⟨⟨c14520 h, c14522 h⟩, ⟨c14525 h, c14527 h⟩⟩⟩⟩, ⟨⟨⟨⟨c14529 h, c14530 h⟩, ⟨c14531, c14532 h⟩⟩, ⟨⟨c14533, c14534 h⟩, ⟨c14535, c14536 h⟩⟩⟩, ⟨⟨⟨c14537, c14538 h⟩, ⟨c14540 h, c14542 h⟩⟩, ⟨⟨c14544 h, c14546 h⟩, ⟨c14547, c14548 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c14549, c14550 h⟩, ⟨c14553 h, c14554 h⟩⟩, ⟨⟨c14557 h, c14558 h⟩, ⟨c14560 h, c14561 h⟩⟩⟩, ⟨⟨⟨c14562 h, c14564 h⟩, ⟨c14565 h, c14566 h⟩⟩, ⟨⟨c14568 h, c14569 h⟩, ⟨c14570 h, c14573 h⟩⟩⟩⟩, ⟨⟨⟨⟨c14574 h, c14575⟩, ⟨c14576, c14577⟩⟩, ⟨⟨c14578, c14579⟩, ⟨c14580 h, c14581⟩⟩⟩, ⟨⟨⟨c14582 h, c14583⟩, ⟨c14584, c14585⟩⟩, ⟨⟨c14586 h, c14587⟩, ⟨c14588 h, c14590 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c14591, c14592 h⟩, ⟨c14593 h, c14594 h⟩⟩, ⟨⟨c14896 h, c14898 h⟩, ⟨c14899 h, c14902 h⟩⟩⟩, ⟨⟨⟨c14904 h, c14905 h⟩, ⟨c14911 h, c14914 h⟩⟩, ⟨⟨c14920 h, c14925 h⟩, ⟨c14929 h, c14933 h⟩⟩⟩⟩, ⟨⟨⟨⟨c14937 h, c14943 h⟩, ⟨c14951 h, c14957 h⟩⟩, ⟨⟨c14961 h, c14965 h⟩, ⟨c14966 h, c14967 h⟩⟩⟩, ⟨⟨⟨c14968 h, c14973 h⟩, ⟨c14974 h, c14982 h⟩⟩, ⟨⟨c14983 h, c14986 h⟩, ⟨c14991 h, c14994 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c14996 h, c14998 h⟩, ⟨c14999 h, c15000 h⟩⟩, ⟨⟨c15001 h, c15002 h⟩, ⟨c15006 h, c15008 h⟩⟩⟩, ⟨⟨⟨c15010 h, c15011⟩, ⟨c15012 h, c15013⟩⟩, ⟨⟨c15014 h, c15015⟩, ⟨c15016 h, c15017⟩⟩⟩⟩, ⟨⟨⟨⟨c15018 h, c15021 h⟩, ⟨c15025 h, c15027⟩⟩, ⟨⟨c15028 h, c15029⟩, ⟨c15030 h, c15032 h⟩⟩⟩, ⟨⟨⟨c15033 h, c15034 h⟩, ⟨c15036 h, c15038 h⟩⟩, ⟨⟨c15040 h, c15041 h⟩, ⟨c15042 h, c15045 h⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨c15046 h, c15050 h⟩, ⟨c15051 h, c15052 h⟩⟩, ⟨⟨c15053 h, c15054 h⟩, ⟨c15059 h, c15060 h⟩⟩⟩, ⟨⟨⟨c15062 h, c15063⟩, ⟨c15064 h, c15065⟩⟩, ⟨⟨c15067, c15068 h⟩, ⟨c15069, c15072 h⟩⟩⟩⟩, ⟨⟨⟨⟨c15073 h, c15074 h⟩, ⟨c15076 h, c15077 h⟩⟩, ⟨⟨c15078 h, c15079⟩, ⟨c15080 h, c15081⟩⟩⟩, ⟨⟨⟨c15084 h, c15085 h⟩, ⟨c15086 h, c15089 h⟩⟩, ⟨⟨c15090 h, c15092 h⟩, ⟨c15093 h, c15094 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c15097 h, c15098 h⟩, ⟨c15100 h, c15101 h⟩⟩, ⟨⟨c15102 h, c15104 h⟩, ⟨c15106 h, c15107⟩⟩⟩, ⟨⟨⟨c15108, c15109⟩, ⟨c15110, c15111⟩⟩, ⟨⟨c15112 h, c15113⟩, ⟨c15115, c15116⟩⟩⟩⟩, ⟨⟨⟨⟨c15117, c15118 h⟩, ⟨c15119, c15120 h⟩⟩, ⟨⟨c15121, c15122 h⟩, ⟨c15123, c15124 h⟩⟩⟩, ⟨⟨⟨c15125 h, c15126 h⟩, ⟨c15168 h, c15176 h⟩⟩, ⟨⟨c15183 h, c15187 h⟩, ⟨c15191 h, c15195 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c15198 h, c15202 h⟩, ⟨c15210 h, c15216 h⟩⟩, ⟨⟨c15218 h, c15220 h⟩, ⟨c15222 h, c15226 h⟩⟩⟩, ⟨⟨⟨c15230 h, c15232 h⟩, ⟨c15234 h, c15236 h⟩⟩, ⟨⟨c15237, c15238 h⟩, ⟨c15239, c15240 h⟩⟩⟩⟩, ⟨⟨⟨⟨c15244 h, c15249⟩, ⟨c15253 h, c15258⟩⟩, ⟨⟨c15259, c15260⟩, ⟨c15261 h, c15262 h⟩⟩⟩, ⟨⟨⟨c15355 h, c15356 h⟩, ⟨c15366 h, c15371 h⟩⟩, ⟨⟨c15372 h, c15374 h⟩, ⟨c15376 h, c15381 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c15385 h, c15389 h⟩, ⟨c15390 h, c15393 h⟩⟩, ⟨⟨c15397 h, c15398 h⟩, ⟨c15401 h, c15402 h⟩⟩⟩, ⟨⟨⟨c15406 h, c15409 h⟩, ⟨c15410 h, c15412 h⟩⟩, ⟨⟨c15413 h, c15417 h⟩, ⟨c15421 h, c15422 h⟩⟩⟩⟩, ⟨⟨⟨⟨c15426 h, c15434 h⟩, ⟨c15435 h, c15442 h⟩⟩, ⟨⟨c15446 h, c15450 h⟩, ⟨c15451 h, c15454 h⟩⟩⟩, ⟨⟨⟨c15456 h, c15462 h⟩, ⟨c15464 h, c15466 h⟩⟩, ⟨⟨c15467 h, c15469 h⟩, ⟨c15470 h, c15471⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c15472 h, c15473⟩, ⟨c15474 h, c15475⟩⟩, ⟨⟨c15476 h, c15477⟩, ⟨c15478 h, c15480 h⟩⟩⟩, ⟨⟨⟨c15482 h, c15484 h⟩, ⟨c15485 h, c15486 h⟩⟩, ⟨⟨c15487, c15488 h⟩, ⟨c15489, c15490 h⟩⟩⟩⟩, ⟨⟨⟨⟨c15492 h, c15496 h⟩, ⟨c15497 h, c15500 h⟩⟩, ⟨⟨c15502 h, c15504 h⟩, ⟨c15505 h, c15506 h⟩⟩⟩, ⟨⟨⟨c15511 h, c15512 h⟩, ⟨c15513 h, c15514 h⟩⟩, ⟨⟨c15516 h, c15519 h⟩, ⟨c15521 h, c15522 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c15523, c15525⟩, ⟨c15526 h, c15527⟩⟩, ⟨⟨c15529, c15530 h⟩, ⟨c15533 h, c15534 h⟩⟩⟩, ⟨⟨⟨c15536 h, c15537 h⟩, ⟨c15538 h, c15539⟩⟩, ⟨⟨c15541, c15542 h⟩, ⟨c15544 h, c15545 h⟩⟩⟩⟩, ⟨⟨⟨⟨c15546 h, c15548 h⟩, ⟨c15549 h, c15550 h⟩⟩, ⟨⟨c15552 h, c15554 h⟩, ⟨c15556 h, c15558 h⟩⟩⟩, ⟨⟨⟨c15560 h, c15561 h⟩, ⟨c15562 h, c15565 h⟩⟩, ⟨⟨c15566 h, c15567⟩, ⟨c15568, c15569⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c15570, c15571⟩, ⟨c15572 h, c15573⟩⟩, ⟨⟨c15574 h, c15575⟩, ⟨c15576, c15577⟩⟩⟩, ⟨⟨⟨c15579, c15580 h⟩, ⟨c15581, c15582 h⟩⟩, ⟨⟨c15583, c15584 h⟩, ⟨c15585 h, c15586 h⟩⟩⟩⟩, ⟨⟨⟨⟨c15636 h, c15647 h⟩, ⟨c15655 h, c15662 h⟩⟩, ⟨⟨c15676 h, c15680 h⟩, ⟨c15686 h, c15692 h⟩⟩⟩, ⟨⟨⟨c15696 h, c15699⟩, ⟨c15700 h, c15713 h⟩⟩, ⟨⟨c15718, c15720⟩, ⟨c15722 h, c22835 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c22839 h, c22840 h⟩, ⟨c22841 h, c22842 h⟩⟩, ⟨⟨c22846 h, c22856 h⟩, ⟨c22869 h, c22870 h⟩⟩⟩, ⟨⟨⟨c22872 h, c22877 h⟩, ⟨c22882 h, c22883 h⟩⟩, ⟨⟨c22886 h, c22890 h⟩, ⟨c22892 h, c22894 h⟩⟩⟩⟩, ⟨⟨⟨⟨c22895 h, c22898 h⟩, ⟨c22902 h, c22904 h⟩⟩, ⟨⟨c22907 h, c22908 h⟩, ⟨c22909 h, c22910 h⟩⟩⟩, ⟨⟨⟨c22916 h, c22923 h⟩, ⟨c22924 h, c22927 h⟩⟩, ⟨⟨c22930 h, c22931 h⟩, ⟨c22934 h, c22938 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c22940 h, c22943 h⟩, ⟨c22944 h, c22945 h⟩⟩, ⟨⟨c22946 h, c22952 h⟩, ⟨c22959 h, c22960 h⟩⟩⟩, ⟨⟨⟨c22963 h, c22968 h⟩, ⟨c22969 h, c22976 h⟩⟩, ⟨⟨c22983 h, c22987 h⟩, ⟨c22990 h, c22994 h⟩⟩⟩⟩, ⟨⟨⟨⟨c22996 h, c23004 h⟩, ⟨c23005, c23006 h⟩⟩, ⟨⟨c23007 h, c23008 h⟩, ⟨c23009, c23010 h⟩⟩⟩, ⟨⟨⟨c23011 h, c23012 h⟩, ⟨c23014 h, c23016 h⟩⟩, ⟨⟨c23017, c23018⟩, ⟨c23020 h, c23022 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c23023, c23024⟩, ⟨c23026 h, c23028 h⟩⟩, ⟨⟨c23032 h, c23033⟩, ⟨c23034 h, c23035⟩⟩⟩, ⟨⟨⟨c23036 h, c23038 h⟩, ⟨c23040 h, c23041⟩⟩, ⟨⟨c23042, c23044 h⟩, ⟨c23046 h, c23050 h⟩⟩⟩⟩, ⟨⟨⟨⟨c23051, c23052 h⟩, ⟨c23053, c23054 h⟩⟩, ⟨⟨c23058 h, c23062 h⟩, ⟨c23063, c23064 h⟩⟩⟩, ⟨⟨⟨c23065, c23066 h⟩, ⟨c23067 h, c23068 h⟩⟩, ⟨⟨c26798 h, c26800 h⟩, ⟨c26802 h, c26804 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c26814 h, c26820 h⟩, ⟨c26827 h, c26828 h⟩⟩, ⟨⟨c26830 h, c26835 h⟩, ⟨c26838 h, c26840 h⟩⟩⟩, ⟨⟨⟨c26841 h, c26844 h⟩, ⟨c26845 h, c26847⟩⟩, ⟨⟨c26848 h, c26849⟩, ⟨c26850 h, c26852 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26853 h, c26856 h⟩, ⟨c26857 h, c26859⟩⟩, ⟨⟨c26860 h, c26861⟩, ⟨c26862 h, c26866 h⟩⟩⟩, ⟨⟨⟨c26867 h, c26868 h⟩, ⟨c26869 h, c26874 h⟩⟩, ⟨⟨c26876 h, c26881 h⟩, ⟨c26882 h, c26885 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26886 h, c26888 h⟩, ⟨c26889 h, c26892 h⟩⟩, ⟨⟨c26893 h, c26895⟩, ⟨c26896 h, c26897⟩⟩⟩, ⟨⟨⟨c26898 h, c26902 h⟩, ⟨c26903 h, c26904 h⟩⟩, ⟨⟨c26910 h, c26912 h⟩, ⟨c26917 h, c26918 h⟩⟩⟩⟩, ⟨⟨⟨⟨c26921 h, c26922 h⟩, ⟨c26926 h, c26928 h⟩⟩, ⟨⟨c26934 h, c26935 h⟩, ⟨c26941 h, c26942 h⟩⟩⟩, ⟨⟨⟨c26945 h, c26946 h⟩, ⟨c26948 h, c26949 h⟩⟩, ⟨⟨c26950 h, c26952 h⟩, ⟨c26954 h, c26960 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c26962 h, c26964 h⟩, ⟨c26965 h, c26966 h⟩⟩, ⟨⟨c26968 h, c26969 h⟩, ⟨c26970 h, c26971⟩⟩⟩, ⟨⟨⟨c26972 h, c26973⟩, ⟨c26974 h, c26975⟩⟩, ⟨⟨c26976, c26977⟩, ⟨c26978 h, c26979⟩⟩⟩⟩, ⟨⟨⟨⟨c26980 h, c26981⟩, ⟨c26982, c26984 h⟩⟩, ⟨⟨c26985 h, c26986 h⟩, ⟨c26988 h, c26990 h⟩⟩⟩, ⟨⟨⟨c26991, c26992 h⟩, ⟨c26993, c26994 h⟩⟩, ⟨⟨c26995, c26996 h⟩, ⟨c26997, c26998 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c26999, c27000⟩, ⟨c27002 h, c27004 h⟩⟩, ⟨⟨c27006 h, c27008 h⟩, ⟨c27009, c27010 h⟩⟩⟩, ⟨⟨⟨c27011, c27012 h⟩, ⟨c27014 h, c27016 h⟩⟩, ⟨⟨c27018 h, c27020 h⟩, ⟨c27021, c27022 h⟩⟩⟩⟩, ⟨⟨⟨⟨c27023, c27024 h⟩, ⟨c27025 h, c27026 h⟩⟩, ⟨⟨c28275 h, c28280 h⟩, ⟨c28282 h, c28306 h⟩⟩⟩, ⟨⟨⟨c28314 h, c28324 h⟩, ⟨c28326 h, c28338 h⟩⟩, ⟨⟨c28345 h, c28348 h⟩, ⟨c28366 h, c28379 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c28380 h, c28382 h⟩, ⟨c28391, c28395⟩⟩, ⟨⟨c28402 h, c28407⟩, ⟨c28413 h, c28414 h⟩⟩⟩, ⟨⟨⟨c28422 h, c28428 h⟩, ⟨c28430 h, c28434 h⟩⟩, ⟨⟨c28444 h, c28448 h⟩, ⟨c28452 h, c28454 h⟩⟩⟩⟩, ⟨⟨⟨⟨c28460 h, c28464 h⟩, ⟨c28466 h, c28474 h⟩⟩, ⟨⟨c28482 h, c28487⟩, ⟨c28489, c28491⟩⟩⟩, ⟨⟨⟨c28492 h, c28495⟩, ⟨c28498 h, c28502 h⟩⟩, ⟨⟨c28505 h, c50394 h⟩, ⟨c50402 h, c50416 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c50424 h, c50436 h⟩, ⟨c50440 h, c50447 h⟩⟩, ⟨⟨c50451 h, c50454 h⟩, ⟨c50459 h, c50462 h⟩⟩⟩, ⟨⟨⟨c50464 h, c50466 h⟩, ⟨c50468 h, c50469⟩⟩, ⟨⟨c50470, c50472 h⟩, ⟨c50477 h, c50480 h⟩⟩⟩⟩, ⟨⟨⟨⟨c50482 h, c50484 h⟩, ⟨c50486 h, c50487⟩⟩, ⟨⟨c50488, c50494 h⟩, ⟨c50503 h, c50508 h⟩⟩⟩, ⟨⟨⟨c50512 h, c50516 h⟩, ⟨c50520 h, c50521⟩⟩, ⟨⟨c50523, c50526 h⟩, ⟨c50531 h, c50534 h⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c50536 h, c50538 h⟩, ⟨c50540 h, c50541⟩⟩, ⟨⟨c50542, c50548 h⟩, ⟨c50557 h, c50562 h⟩⟩⟩, ⟨⟨⟨c50566 h, c50570 h⟩, ⟨c50574 h, c50575⟩⟩, ⟨⟨c50577, c50584 h⟩, ⟨c50588 h, c50596 h⟩⟩⟩⟩, ⟨⟨⟨c50600 h, c50606 h⟩, ⟨c50608 h, c50612 h⟩⟩, ⟨⟨c50614 h, c50615 h⟩, c50616 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble112461
