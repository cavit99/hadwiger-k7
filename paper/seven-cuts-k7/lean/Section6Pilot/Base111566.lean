import Section6Pilot.Attach111566
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.PairedIndex

namespace Section6Pilot.Assemble111566
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask111566 Attach111566 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def pair_0 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (0, true) | 2 => (2, true) | 3 => (0, false) | 4 => (1, false) | _ => (2, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 3 | (0, true) => 1 | (1, false) => 4 | (1, true) => 0 | (2, false) => 5 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_1 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (0, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 0 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_2 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (2, false) | 2 => (0, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 2 | (1, false) => 5 | (1, true) => 0 | (2, false) => 1 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_3 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, true) | 2 => (1, true) | 3 => (0, false) | 4 => (1, false) | _ => (2, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 3 | (0, true) => 0 | (1, false) => 4 | (1, true) => 2 | (2, false) => 5 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_4 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 1 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_5 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (1, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 2 | (2, false) => 1 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_6 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (1, true) | 2 => (0, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 2 | (1, false) => 5 | (1, true) => 1 | (2, false) => 0 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_7 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, true) | 2 => (2, true) | 3 => (2, false) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 1 | (2, false) => 3 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_8 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (0, true) | 2 => (1, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 2 | (2, false) => 0 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_9 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (2, false) | 2 => (0, true) | 3 => (1, true) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 2 | (1, false) => 0 | (1, true) => 3 | (2, false) => 1 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_10 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (2, false) | 2 => (2, true) | 3 => (0, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 3 | (1, false) => 5 | (1, true) => 0 | (2, false) => 1 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_11 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (2, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 3 | (2, false) => 1 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_12 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, true) | 2 => (2, false) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 3 | (2, false) => 2 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_13 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (0, true) | 2 => (2, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 1 | (1, false) => 5 | (1, true) => 3 | (2, false) => 0 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_14 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, false) | 2 => (1, true) | 3 => (2, false) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 0 | (1, false) => 1 | (1, true) => 2 | (2, false) => 3 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_15 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, true) | 1 => (2, false) | 2 => (0, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 2 | (1, false) => 5 | (1, true) => 3 | (2, false) => 1 | _ => 0
  left_inv := by decide
  right_inv := by decide

def pair_16 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (2, true) | 2 => (1, true) | 3 => (0, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 3 | (1, false) => 5 | (1, true) => 2 | (2, false) => 0 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_17 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (2, false) | 1 => (2, true) | 2 => (0, true) | 3 => (1, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 2 | (1, false) => 5 | (1, true) => 3 | (2, false) => 0 | _ => 1
  left_inv := by decide
  right_inv := by decide

def pair_18 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (1, true) | 2 => (0, true) | 3 => (2, false) | 4 => (2, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 2 | (1, false) => 0 | (1, true) => 1 | (2, false) => 3 | _ => 4
  left_inv := by decide
  right_inv := by decide

def pair_19 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, true) | 1 => (1, false) | 2 => (2, true) | 3 => (2, false) | 4 => (0, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 4 | (1, false) => 1 | (1, true) => 0 | (2, false) => 3 | _ => 2
  left_inv := by decide
  right_inv := by decide

def pair_20 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (1, false) | 1 => (1, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, true) | _ => (0, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 5 | (0, true) => 4 | (1, false) => 0 | (1, true) => 1 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 3423 then
    if k < 1909 then
      if k < 1259 then
        if k < 1013 then
          if k < 775 then
            if k < 619 then
              match k with
              | 525 => ordFull t A {0,1,5} {2,3,6} 4 6
              | 526 => ordFull t B {0,1,5} {2,3,6} 4 6
              | 527 => ordFull t A {2,3,6} {0,1,5} 4 5
              | 528 => ordFull t B {2,3,6} {0,1,5} 4 5
              | 551 => Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 553 => Paired.Projects G t A (PairedIndex.edgeSet 527360)
              | 555 => Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 557 => Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 559 => Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 561 => Paired.Projects G t A (PairedIndex.edgeSet 134144)
              | 567 => Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | 569 => Paired.Projects G t A (PairedIndex.edgeSet 526337)
              | 571 => Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 573 => Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 575 => Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 577 => Paired.Projects G t A (PairedIndex.edgeSet 133121)
              | 583 => Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 585 => Paired.Projects G t A (PairedIndex.edgeSet 526336)
              | 587 => Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 589 => Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 591 => Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 593 => Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 599 => Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 601 => Paired.Projects G t A (PairedIndex.edgeSet 525313)
              | 603 => Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 605 => Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | 607 => Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 609 => Paired.Projects G t A (PairedIndex.edgeSet 132097)
              | _ => False
            else
              match k with
              | 619 => Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 621 => Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | 657 => Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 659 => Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 661 => Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 663 => Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 665 => Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 667 => Paired.Projects G t A (PairedIndex.edgeSet 394240)
              | 673 => Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 675 => Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 677 => Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 679 => Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 681 => Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 683 => Paired.Projects G t A (PairedIndex.edgeSet 263200)
              | 687 => Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 699 => Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 701 => Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 703 => Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 705 => Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 707 => Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 709 => Paired.Projects G t A (PairedIndex.edgeSet 132128)
              | 753 => Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 755 => Paired.Projects G t A (PairedIndex.edgeSet 396288)
              | 757 => Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 759 => Paired.Projects G t A (PairedIndex.edgeSet 265248)
              | 763 => Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 765 => Paired.Projects G t A (PairedIndex.edgeSet 134176)
              | 769 => Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 771 => Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | _ => False
          else
            if k < 963 then
              match k with
              | 775 => Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 777 => Paired.Projects G t A (PairedIndex.edgeSet 395265)
              | 779 => Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 781 => Paired.Projects G t A (PairedIndex.edgeSet 264225)
              | 785 => Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 787 => Paired.Projects G t A (PairedIndex.edgeSet 133153)
              | 791 => Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 793 => Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 811 => Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 813 => Paired.Projects G t A (PairedIndex.edgeSet 394241)
              | 815 => Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 817 => Paired.Projects G t A (PairedIndex.edgeSet 263201)
              | 821 => Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 823 => Paired.Projects G t A (PairedIndex.edgeSet 132129)
              | 827 => Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 829 => Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 847 => Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 849 => Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 851 => Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 853 => Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 857 => Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 859 => Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 951 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 953 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 955 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 957 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 959 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 961 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | _ => False
            else
              match k with
              | 963 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 965 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 967 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 969 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 971 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 973 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312)
              | 975 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 977 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 979 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 982 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 985 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 987 => Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 988 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 989 => Paired.Projects G t A (PairedIndex.edgeSet 527392)
              | 991 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 993 => Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 994 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 995 => Paired.Projects G t A (PairedIndex.edgeSet 526369)
              | 997 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 999 => Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 1000 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 1001 => Paired.Projects G t A (PairedIndex.edgeSet 526368)
              | 1003 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 1005 => Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 1006 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 1007 => Paired.Projects G t A (PairedIndex.edgeSet 525345)
              | 1009 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 1011 => Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | 1012 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | _ => False
        else
          if k < 1201 then
            if k < 1151 then
              match k with
              | 1013 => Paired.Projects G t A (PairedIndex.edgeSet 525344)
              | 1015 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 1017 => Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 1018 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 1019 => Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 1105 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1107 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 1109 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 1111 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 1113 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 1115 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | 1117 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 1119 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 1121 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 1123 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 1125 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 1127 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312)
              | 1129 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1131 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 1133 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 1135 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 1137 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 1139 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 1141 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 1143 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 1145 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 1147 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 1149 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | _ => False
            else
              match k with
              | 1151 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 1153 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 1155 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | 1157 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 1159 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 1177 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1178 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1179 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 1180 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 1181 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 1182 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 1183 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 1184 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 1185 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 1186 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 1187 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 1188 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 1189 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 1190 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 1191 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 1192 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 1193 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 1194 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288)
              | 1195 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 1196 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248)
              | 1197 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 1198 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 1199 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 1200 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176)
              | _ => False
          else
            if k < 1230 then
              match k with
              | 1201 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 1202 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144)
              | 1203 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 1204 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 1205 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 1206 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 1207 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 1208 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265)
              | 1209 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 1210 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225)
              | 1211 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 1212 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 1213 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 1214 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153)
              | 1215 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 1216 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121)
              | 1217 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 1218 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 1219 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 1220 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 1221 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 1222 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 1223 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 1224 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 1225 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 1226 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 1227 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 1228 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 1229 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | _ => False
            else
              match k with
              | 1230 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 1231 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 1232 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 1233 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 1234 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 1235 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 1236 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241)
              | 1237 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 1238 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201)
              | 1239 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 1240 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | 1241 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 1242 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129)
              | 1243 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 1244 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097)
              | 1245 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 1246 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 1247 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 1248 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 1249 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 1250 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240)
              | 1251 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 1252 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200)
              | 1253 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 1254 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | 1255 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 1256 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128)
              | 1257 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 1258 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096)
              | _ => False
      else
        if k < 1662 then
          if k < 1414 then
            if k < 1385 then
              match k with
              | 1259 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 1260 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 1261 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1262 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1263 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 1264 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 1265 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 1266 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 1267 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 1268 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 1269 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 1270 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 1271 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 1272 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 1273 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 1274 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 1373 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1374 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1375 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 1376 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 1377 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 1378 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 1379 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 1380 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 1381 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 1382 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 1383 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 1384 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | _ => False
            else
              match k with
              | 1385 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 1386 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 1387 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1388 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1389 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 1390 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 1391 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 1392 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 1393 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 1394 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 1395 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 1396 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 1397 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 1398 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 1399 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 1400 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 1401 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1402 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1403 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 1404 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 1405 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 1406 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 1407 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 1408 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 1409 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 1410 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 1411 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 1412 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 1413 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | _ => False
          else
            if k < 1523 then
              match k with
              | 1414 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 1416 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1418 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1419 => Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 1420 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 1421 => Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 1422 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 1423 => Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 1424 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 1425 => Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 1426 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 1427 => Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 1428 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 1429 => Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 1430 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 1431 => Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 1432 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 1433 => Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 1434 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 1435 => Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 1436 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 1437 => Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 1438 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 1439 => Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 1440 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 1441 => Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 1442 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 1519 => Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 1521 => Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | _ => False
            else
              match k with
              | 1523 => Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 1525 => Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 1529 => Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 1531 => Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 1539 => Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 1541 => Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 1543 => Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 1545 => Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 1549 => Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 1551 => Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 1559 => Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | 1561 => Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 1563 => Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | 1565 => Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 1567 => Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 1569 => Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 1571 => Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 1573 => Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 1651 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1652 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1653 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 1654 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 1655 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 1656 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 1657 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 1658 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 1659 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 1660 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 1661 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | _ => False
        else
          if k < 1719 then
            if k < 1690 then
              match k with
              | 1662 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 1663 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1664 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1665 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 1666 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 1667 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 1668 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | 1669 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 1670 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 1671 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 1672 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 1673 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 1674 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 1675 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 1676 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 1677 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 1678 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 1679 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1680 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1681 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 1682 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 1683 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 1684 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 1685 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 1686 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 1687 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 1688 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 1689 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | _ => False
            else
              match k with
              | 1690 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 1691 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1692 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1693 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 1694 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 1695 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | 1696 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 1697 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | 1698 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 1699 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 1700 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 1701 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 1702 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 1703 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 1704 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 1705 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 1706 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 1707 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1708 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1709 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 1710 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 1711 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 1712 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 1713 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 1714 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 1715 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 1716 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 1717 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 1718 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | _ => False
          else
            if k < 1748 then
              match k with
              | 1719 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 1720 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 1721 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1722 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1723 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 1724 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 1725 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 1726 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 1727 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 1728 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 1729 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 1730 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 1731 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 1732 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 1733 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 1734 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 1735 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1736 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1737 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 1738 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 1739 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 1740 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 1741 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 1742 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 1743 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 1744 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 1745 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 1746 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 1747 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | _ => False
            else
              match k with
              | 1748 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 1749 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1750 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1751 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 1752 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 1753 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 1754 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 1755 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 1756 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 1757 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 1758 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 1759 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 1760 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 1761 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 1762 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 1895 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1896 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1897 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 1898 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 1899 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 1900 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 1901 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 1902 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 1903 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 1904 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 1905 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 1906 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 1907 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 1908 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | _ => False
    else
      if k < 2316 then
        if k < 2025 then
          if k < 1968 then
            if k < 1937 then
              match k with
              | 1909 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 1910 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 1911 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 1912 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 1913 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 1914 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 1915 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 1916 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 1917 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 1918 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 1919 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 1920 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 1921 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 1922 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 1923 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1924 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1925 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 1926 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 1927 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 1928 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 1929 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 1930 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 1931 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 1932 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 1933 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 1934 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 1935 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 1936 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | _ => False
            else
              match k with
              | 1937 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 1938 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 1939 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 1940 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 1941 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 1942 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 1943 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 1944 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 1945 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 1946 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 1947 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 1948 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 1949 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 1950 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 1953 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 1954 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 1955 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 1956 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 1957 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 1958 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 1959 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 1960 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 1961 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 1962 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 1963 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 1964 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 1965 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 1966 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 1967 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | _ => False
          else
            if k < 1996 then
              match k with
              | 1968 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 1969 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 1970 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288)
              | 1971 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 1972 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265)
              | 1973 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 1974 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 1975 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 1976 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241)
              | 1977 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 1978 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240)
              | 1979 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 1980 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 1981 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 1982 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 1983 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 1984 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248)
              | 1985 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 1986 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225)
              | 1987 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 1988 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 1989 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 1990 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201)
              | 1991 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 1992 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200)
              | 1993 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 1994 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 1995 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | _ => False
            else
              match k with
              | 1996 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 1997 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 1998 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 1999 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 2000 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 2001 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 2002 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 2003 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 2004 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | 2005 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 2006 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | 2007 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 2008 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 2009 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 2010 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 2011 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 2012 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176)
              | 2013 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 2014 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153)
              | 2015 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 2016 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 2017 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 2018 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129)
              | 2019 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 2020 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128)
              | 2021 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 2022 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 2023 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 2024 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | _ => False
        else
          if k < 2168 then
            if k < 2139 then
              match k with
              | 2025 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 2026 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144)
              | 2027 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 2028 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121)
              | 2029 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 2030 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 2031 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 2032 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097)
              | 2033 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 2034 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096)
              | 2035 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 2036 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 2037 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 2038 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 2039 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 2040 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 2041 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 2042 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 2043 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 2044 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 2045 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 2046 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 2047 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 2048 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 2049 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 2050 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 2137 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 2138 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | _ => False
            else
              match k with
              | 2139 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 2140 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 2141 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 2142 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 2143 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 2144 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 2145 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 2146 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 2147 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 2148 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 2149 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 2150 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 2151 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 2152 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 2153 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 2154 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | 2155 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 2156 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 2157 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 2158 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 2159 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 2160 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 2161 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 2162 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 2163 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 2164 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 2165 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 2166 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 2167 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | _ => False
          else
            if k < 2230 then
              match k with
              | 2168 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 2169 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 2170 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 2171 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 2172 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 2173 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 2174 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 2175 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 2176 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 2177 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 2178 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 2179 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 2180 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 2181 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | 2182 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 2183 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | 2184 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 2185 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 2186 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 2187 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 2188 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 2189 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 2190 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 2191 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 2192 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 2222 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 2224 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 2226 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 2228 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | _ => False
            else
              match k with
              | 2230 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 2232 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 2234 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 2236 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 2238 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360)
              | 2240 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337)
              | 2242 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
              | 2244 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313)
              | 2246 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312)
              | 2248 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 2250 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 2252 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 2254 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 2256 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 2258 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 2260 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 2262 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 2264 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 2266 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392)
              | 2268 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369)
              | 2270 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368)
              | 2272 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345)
              | 2274 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344)
              | 2276 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 2311 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 2312 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 2313 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 2314 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 2315 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | _ => False
      else
        if k < 2631 then
          if k < 2573 then
            if k < 2344 then
              match k with
              | 2316 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 2317 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 2318 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 2319 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 2320 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 2321 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 2322 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 2323 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 2324 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 2325 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 2326 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 2327 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 2328 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | 2329 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 2330 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 2331 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 2332 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 2333 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 2334 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 2335 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 2336 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 2337 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 2338 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 2339 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 2340 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 2341 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 2342 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 2343 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | _ => False
            else
              match k with
              | 2344 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 2345 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 2346 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 2347 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 2348 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 2349 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 2350 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 2351 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 2352 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 2353 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 2354 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 2355 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | 2356 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 2357 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | 2358 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 2359 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 2360 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 2361 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 2362 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 2363 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 2364 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 2365 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 2366 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 2567 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 2568 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 2569 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 2570 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 2571 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 2572 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | _ => False
          else
            if k < 2602 then
              match k with
              | 2573 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 2574 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 2575 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 2576 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 2577 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 2578 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 2579 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 2580 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 2581 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 2582 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 2583 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 2584 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288)
              | 2585 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 2586 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248)
              | 2587 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 2588 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 2589 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 2590 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176)
              | 2591 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 2592 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144)
              | 2593 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 2594 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 2595 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 2596 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 2597 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 2598 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265)
              | 2599 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 2600 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225)
              | 2601 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | _ => False
            else
              match k with
              | 2602 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 2603 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 2604 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153)
              | 2605 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 2606 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121)
              | 2607 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 2608 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 2609 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 2610 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 2611 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 2612 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 2613 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 2614 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 2615 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 2616 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 2617 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 2618 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 2619 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 2620 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 2621 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 2622 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 2623 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 2624 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 2625 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 2626 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241)
              | 2627 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 2628 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201)
              | 2629 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 2630 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | _ => False
        else
          if k < 3167 then
            if k < 2659 then
              match k with
              | 2631 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 2632 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129)
              | 2633 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 2634 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097)
              | 2635 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 2636 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 2637 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 2638 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 2639 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 2640 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240)
              | 2641 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 2642 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200)
              | 2643 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 2644 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | 2645 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 2646 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128)
              | 2647 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 2648 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096)
              | 2649 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 2650 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 2651 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 2652 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 2653 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 2654 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 2655 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 2656 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 2657 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 2658 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | _ => False
            else
              match k with
              | 2659 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 2660 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 2661 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 2662 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 2663 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 2664 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 3121 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 3123 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 3125 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 3127 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 3129 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 3131 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 3133 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 3135 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 3137 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 3139 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 3141 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 3143 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 3145 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 3147 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 3149 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 3151 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 3153 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 3155 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 3157 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 3159 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 3161 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 3163 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 3165 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | _ => False
          else
            if k < 3226 then
              match k with
              | 3167 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 3169 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 3171 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 3173 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 3175 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 3177 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 3179 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 3181 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 3183 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 3185 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 3187 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 3189 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 3191 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 3193 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 3195 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 3197 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 3199 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 3201 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 3203 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 3205 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 3207 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 3209 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 3211 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 3213 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 3215 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 3217 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 3223 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 3224 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 3225 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | _ => False
            else
              match k with
              | 3226 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 3227 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 3228 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 3229 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 3230 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 3231 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 3232 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 3233 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 3234 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 3235 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 3236 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 3237 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 3238 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 3239 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 3240 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 3241 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 3242 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | 3243 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 3244 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 3245 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 3246 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | 3247 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 3248 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 3249 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 3250 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 3415 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 3417 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 3419 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 3421 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | _ => False
  else
    if k < 9051 then
      if k < 4286 then
        if k < 4041 then
          if k < 3846 then
            if k < 3817 then
              match k with
              | 3423 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 3425 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 3427 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 3429 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 3431 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 3433 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 3435 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | 3437 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 3439 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 3441 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 3443 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 3445 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 3447 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 3449 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 3451 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 3453 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 3455 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 3457 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 3459 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312)
              | 3461 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | 3463 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 3465 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 3467 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 3469 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 3813 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 3814 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 3815 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 3816 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | _ => False
            else
              match k with
              | 3817 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 3818 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 3819 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 3820 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 3821 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 3822 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 3823 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 3824 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 3825 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 3826 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 3827 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 3828 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 3829 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 3830 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 3831 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 3832 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 3833 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 3834 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 3835 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 3836 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 3837 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 3838 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 3839 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 3840 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 3841 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 3842 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 3843 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 3844 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 3845 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | _ => False
          else
            if k < 4012 then
              match k with
              | 3846 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 3847 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 3848 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 3849 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 3850 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 3851 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 3852 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 3853 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 3854 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 3855 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 3856 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 3857 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 3858 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 3859 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 3860 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 3861 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 3862 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 3863 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 3864 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 3865 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 3866 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 3867 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 3868 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 4007 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4008 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4009 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 4010 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 4011 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | _ => False
            else
              match k with
              | 4012 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 4013 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 4014 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 4015 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 4016 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 4017 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 4018 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 4019 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 4020 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 4021 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 4022 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4023 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 4024 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 4025 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 4026 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 4027 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 4028 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 4029 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 4030 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 4031 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 4032 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 4033 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 4034 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 4035 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 4036 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 4037 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 4038 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 4039 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 4040 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | _ => False
        else
          if k < 4218 then
            if k < 4189 then
              match k with
              | 4041 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 4042 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 4043 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 4044 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 4045 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 4046 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 4047 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 4048 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 4049 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 4050 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 4051 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 4052 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 4053 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 4054 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 4055 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 4056 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 4057 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 4058 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 4059 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 4060 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 4061 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 4062 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 4183 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4184 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4185 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 4186 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 4187 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 4188 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | _ => False
            else
              match k with
              | 4189 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 4190 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | 4191 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 4192 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 4193 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 4194 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 4195 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 4196 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4197 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 4198 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 4199 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 4200 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 4201 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 4202 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 4203 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 4204 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 4205 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 4206 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 4207 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 4208 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4209 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 4210 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 4211 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 4212 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 4213 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 4214 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 4215 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 4216 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 4217 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | _ => False
          else
            if k < 4257 then
              match k with
              | 4218 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 4219 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 4220 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 4221 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | 4222 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 4223 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 4224 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 4225 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 4226 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 4227 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 4228 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 4229 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 4230 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 4231 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 4232 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 4233 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 4234 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 4235 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 4236 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 4237 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 4238 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 4249 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 4250 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4251 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | 4252 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 4253 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 4254 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 4255 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 4256 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | _ => False
            else
              match k with
              | 4257 => Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 4258 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 4259 => Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 4260 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 4261 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 4262 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 4263 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 4264 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 4265 => Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 4266 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 4267 => Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 4268 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 4269 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 4270 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 4271 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 4272 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 4273 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 4274 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 4275 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 4276 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 4277 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 4278 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 4279 => Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 4280 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 4281 => Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 4282 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 4283 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 4284 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 4285 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | _ => False
      else
        if k < 8285 then
          if k < 5521 then
            if k < 4938 then
              match k with
              | 4286 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 4287 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 4288 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 4289 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 4290 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 4291 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 4292 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4293 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 4294 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 4295 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 4296 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 4904 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 4906 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 4908 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 4910 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600)
              | 4912 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 4914 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560)
              | 4916 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 4918 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528)
              | 4920 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 4922 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488)
              | 4924 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 4926 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456)
              | 4928 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 4930 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 4932 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 4934 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 4936 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | _ => False
            else
              match k with
              | 4938 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601)
              | 4940 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 4942 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561)
              | 4944 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 4946 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529)
              | 4948 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 4950 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489)
              | 4952 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 4954 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457)
              | 4956 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 4958 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 5503 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 5504 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 5505 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 5506 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 5507 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 5508 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 5509 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 5510 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 5511 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 5512 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 5513 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 5514 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 5515 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 5516 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 5517 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 5518 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 5519 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 5520 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | _ => False
          else
            if k < 5550 then
              match k with
              | 5521 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 5522 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 5523 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 5524 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 5525 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 5526 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 5527 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 5528 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 5529 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 5530 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 5531 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 5532 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 5533 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 5534 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 5535 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 5536 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 5537 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 5538 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 5539 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 5540 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 5541 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 5542 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 5543 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 5544 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 5545 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 5546 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 5547 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | 5548 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 5549 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | _ => False
            else
              match k with
              | 5550 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 5551 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 5552 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 5553 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 5554 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 5555 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 5556 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 5557 => Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 5558 => Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 8265 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 8266 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 8267 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 8268 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 8269 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 8270 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 8271 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 8272 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 8273 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 8274 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 8275 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 8276 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 8277 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 8278 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 8279 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 8280 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 8281 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 8282 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360)
              | 8283 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | 8284 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337)
              | _ => False
        else
          if k < 8855 then
            if k < 8313 then
              match k with
              | 8285 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 8286 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
              | 8287 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 8288 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313)
              | 8289 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312)
              | 8290 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312)
              | 8291 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 8292 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 8293 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 8294 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 8295 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 8296 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 8297 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 8298 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 8299 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 8300 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 8301 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 8302 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 8303 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 8304 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 8305 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 8306 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 8307 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 8308 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 8309 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 8310 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392)
              | 8311 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 8312 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369)
              | _ => False
            else
              match k with
              | 8313 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 8314 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368)
              | 8315 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 8316 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345)
              | 8317 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | 8318 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344)
              | 8319 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 8320 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 8813 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 8815 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 8817 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 8819 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 8821 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 8823 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 8825 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 8827 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 8829 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 8831 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 8833 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 8835 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 8837 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 8839 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 8841 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 8843 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 8845 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 8847 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 8849 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 8851 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 8853 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | _ => False
          else
            if k < 8912 then
              match k with
              | 8855 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 8857 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 8859 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 8861 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 8863 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 8865 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 8867 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 8869 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 8871 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 8873 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 8875 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 8877 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 8879 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 8881 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 8883 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 8885 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 8887 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 8889 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 8891 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 8893 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 8895 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 8897 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 8899 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 8901 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 8903 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 8905 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 8907 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 8909 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 8911 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | _ => False
            else
              match k with
              | 8912 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 8913 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 8914 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 8915 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 8916 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 8917 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 8918 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 8919 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 8920 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 8921 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 8922 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 8923 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 8924 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 8925 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 8926 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 8927 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 8928 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 8929 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 8930 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 8931 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 8932 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 8933 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 8934 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 8935 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 8936 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 8937 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 8938 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 9049 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9050 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | _ => False
    else
      if k < 11219 then
        if k < 9716 then
          if k < 9183 then
            if k < 9079 then
              match k with
              | 9051 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 9052 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 9053 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 9054 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 9055 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 9056 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 9057 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 9058 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 9059 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 9060 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 9061 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 9062 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 9063 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 9064 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 9065 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 9066 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360)
              | 9067 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | 9068 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337)
              | 9069 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 9070 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
              | 9071 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 9072 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313)
              | 9073 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312)
              | 9074 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312)
              | 9075 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 9076 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 9077 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 9078 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | _ => False
            else
              match k with
              | 9079 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 9080 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 9081 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 9082 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 9083 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 9084 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 9085 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 9086 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 9087 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 9088 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 9089 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 9090 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 9091 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 9092 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 9093 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 9094 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392)
              | 9095 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 9096 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369)
              | 9097 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 9098 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368)
              | 9099 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 9100 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345)
              | 9101 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | 9102 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344)
              | 9103 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 9104 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 9177 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9179 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 9181 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | _ => False
          else
            if k < 9585 then
              match k with
              | 9183 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360)
              | 9185 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 9187 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337)
              | 9189 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 9191 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
              | 9193 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 9195 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313)
              | 9197 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 9199 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312)
              | 9201 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 9203 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 9205 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 9207 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 9209 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 9211 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392)
              | 9213 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 9215 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369)
              | 9217 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 9219 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368)
              | 9221 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 9223 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345)
              | 9225 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 9227 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344)
              | 9229 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 9231 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 9577 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9579 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 9581 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 9583 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | _ => False
            else
              match k with
              | 9585 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 9587 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 9589 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 9591 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 9593 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 9595 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 9597 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 9599 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 9601 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 9603 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 9605 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 9607 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 9609 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 9611 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 9613 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 9615 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 9617 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 9619 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 9621 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 9623 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 9625 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 9627 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | 9629 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 9631 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 9711 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 9712 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 9713 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 9714 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 9715 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
              | _ => False
        else
          if k < 10758 then
            if k < 9744 then
              match k with
              | 9716 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
              | 9717 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 9718 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 9719 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 9720 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | 9721 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880)
              | 9722 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880)
              | 9723 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 9724 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 9725 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 9726 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 9727 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976)
              | 9728 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976)
              | 9729 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 9730 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 9731 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 9732 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 9733 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592)
              | 9734 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592)
              | 9735 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 9736 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 9737 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 9738 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 9739 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688)
              | 9740 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688)
              | 9741 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 9742 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 9743 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | _ => False
            else
              match k with
              | 9744 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 9745 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
              | 9746 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
              | 9747 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 9748 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 9749 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 9750 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 9751 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400)
              | 9752 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400)
              | 10718 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 10720 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864)
              | 10722 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960)
              | 10724 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576)
              | 10726 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672)
              | 10728 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 10730 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384)
              | 10732 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 10734 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865)
              | 10736 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961)
              | 10738 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577)
              | 10740 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673)
              | 10742 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 10744 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385)
              | 10746 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 10748 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896)
              | 10750 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992)
              | 10752 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608)
              | 10754 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704)
              | 10756 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | _ => False
          else
            if k < 11190 then
              match k with
              | 10758 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416)
              | 10760 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 10762 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897)
              | 10764 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993)
              | 10766 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609)
              | 10768 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705)
              | 10770 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 10772 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417)
              | 11169 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 11170 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 11171 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 11172 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 11173 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 11174 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 11175 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 11176 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 11177 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 11178 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 11179 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 11180 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 11181 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 11182 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 11183 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 11184 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 11185 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 11186 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288)
              | 11187 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 11188 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248)
              | 11189 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | _ => False
            else
              match k with
              | 11190 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 11191 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 11192 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176)
              | 11193 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 11194 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144)
              | 11195 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 11196 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 11197 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 11198 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 11199 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 11200 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265)
              | 11201 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 11202 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225)
              | 11203 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 11204 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 11205 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 11206 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153)
              | 11207 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 11208 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121)
              | 11209 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 11210 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 11211 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 11212 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 11213 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 11214 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 11215 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 11216 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 11217 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 11218 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | _ => False
      else
        if k < 12668 then
          if k < 12610 then
            if k < 11247 then
              match k with
              | 11219 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 11220 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 11221 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 11222 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 11223 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 11224 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 11225 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 11226 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 11227 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 11228 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241)
              | 11229 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 11230 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201)
              | 11231 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 11232 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | 11233 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 11234 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129)
              | 11235 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | 11236 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097)
              | 11237 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 11238 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 11239 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 11240 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 11241 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 11242 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240)
              | 11243 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 11244 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200)
              | 11245 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 11246 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | _ => False
            else
              match k with
              | 11247 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 11248 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128)
              | 11249 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 11250 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096)
              | 11251 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 11252 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 11253 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 11254 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 11255 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 11256 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 11257 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 11258 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 11259 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 11260 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 11261 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 11262 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 11263 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 11264 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 11265 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 11266 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 12601 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 12602 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 12603 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 12604 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216)
              | 12605 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 12606 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176)
              | 12607 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 12608 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144)
              | 12609 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | _ => False
          else
            if k < 12639 then
              match k with
              | 12610 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104)
              | 12611 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 12612 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
              | 12613 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 12614 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 12615 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072)
              | 12616 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 12617 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288)
              | 12618 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288)
              | 12619 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248)
              | 12620 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248)
              | 12621 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216)
              | 12622 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216)
              | 12623 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176)
              | 12624 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176)
              | 12625 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144)
              | 12626 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144)
              | 12627 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104)
              | 12628 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 12629 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049)
              | 12630 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 12631 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265)
              | 12632 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265)
              | 12633 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225)
              | 12634 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225)
              | 12635 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193)
              | 12636 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193)
              | 12637 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153)
              | 12638 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153)
              | _ => False
            else
              match k with
              | 12639 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121)
              | 12640 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121)
              | 12641 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081)
              | 12642 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 12643 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
              | 12644 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 12645 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264)
              | 12646 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264)
              | 12647 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224)
              | 12648 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224)
              | 12649 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192)
              | 12650 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192)
              | 12651 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152)
              | 12652 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152)
              | 12653 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
              | 12654 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
              | 12655 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080)
              | 12656 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 12657 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025)
              | 12658 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 12659 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241)
              | 12660 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241)
              | 12661 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201)
              | 12662 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201)
              | 12663 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169)
              | 12664 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169)
              | 12665 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129)
              | 12666 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129)
              | 12667 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097)
              | _ => False
        else
          if k < 13038 then
            if k < 12696 then
              match k with
              | 12668 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097)
              | 12669 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057)
              | 12670 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 12671 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024)
              | 12672 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 12673 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240)
              | 12674 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240)
              | 12675 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200)
              | 12676 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200)
              | 12677 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168)
              | 12678 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168)
              | 12679 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128)
              | 12680 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128)
              | 12681 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096)
              | 12682 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096)
              | 12683 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056)
              | 12684 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 12685 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 12686 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 12687 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 12688 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217)
              | 12689 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 12690 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177)
              | 12691 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 12692 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145)
              | 12693 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 12694 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105)
              | 12695 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | _ => False
            else
              match k with
              | 12696 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073)
              | 12697 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 12698 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 12986 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
              | 12988 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32)
              | 12990 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072)
              | 12992 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104)
              | 12994 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049)
              | 12996 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081)
              | 12998 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
              | 13000 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080)
              | 13002 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025)
              | 13004 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057)
              | 13006 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024)
              | 13008 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056)
              | 13010 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1)
              | 13012 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33)
              | 13014 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
              | 13016 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320)
              | 13018 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360)
              | 13020 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392)
              | 13022 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337)
              | 13024 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369)
              | 13026 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
              | 13028 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368)
              | 13030 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313)
              | 13032 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345)
              | 13034 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312)
              | 13036 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344)
              | _ => False
          else
            if k < 13707 then
              match k with
              | 13038 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289)
              | 13040 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321)
              | 13653 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 13655 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216)
              | 13657 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176)
              | 13659 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144)
              | 13661 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104)
              | 13663 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
              | 13665 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 13667 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 13669 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217)
              | 13671 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177)
              | 13673 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145)
              | 13675 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105)
              | 13677 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073)
              | 13679 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 13681 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 13683 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600)
              | 13685 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560)
              | 13687 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528)
              | 13689 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488)
              | 13691 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456)
              | 13693 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 13695 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 13697 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601)
              | 13699 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561)
              | 13701 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529)
              | 13703 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489)
              | 13705 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457)
              | _ => False
            else
              match k with
              | 13707 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | 13901 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
              | 13903 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32)
              | 13905 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1)
              | 13907 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33)
              | 13909 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864)
              | 13911 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896)
              | 13913 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865)
              | 13915 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897)
              | 13917 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960)
              | 13919 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992)
              | 13921 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961)
              | 13923 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993)
              | 13925 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576)
              | 13927 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608)
              | 13929 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577)
              | 13931 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609)
              | 13933 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672)
              | 13935 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704)
              | 13937 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673)
              | 13939 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705)
              | 13941 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
              | 13943 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320)
              | 13945 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289)
              | 13947 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321)
              | 13949 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384)
              | 13951 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416)
              | 13953 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385)
              | 13955 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417)
              | _ => False

def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach111566.val t A B (rest t A B)

theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 62) (hid : (if rev then 62 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 62 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach111566.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 62) (hid : (if rev then 62 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 62 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach111566.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 62) (hid : (if rev then 62 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 62 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach111566.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 62)
    (hid : (if rev then 62 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 62 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach111566.val Selector.valuation
  rw [show (if rev then 62 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 62)
    (hid : (if rev then 62 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (62 + k + 1) := by
  unfold v Attach111566.val Selector.valuation
  have hlen : 62 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

theorem aux525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 525 ↔ ordFull t A {0,1,5} {2,3,6} 4 6 := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 525 (by decide)]
  rfl

theorem aux526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 526 ↔ ordFull t B {0,1,5} {2,3,6} 4 6 := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 526 (by decide)]
  rfl

theorem aux527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 527 ↔ ordFull t A {2,3,6} {0,1,5} 4 5 := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 527 (by decide)]
  rfl

theorem aux528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 528 ↔ ordFull t B {2,3,6} {0,1,5} 4 5 := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 528 (by decide)]
  rfl

theorem aux551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 551 ↔ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 551 (by decide)]
  rfl

theorem aux553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 553 ↔ Paired.Projects G t A (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 553 (by decide)]
  rfl

theorem aux555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 555 ↔ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 555 (by decide)]
  rfl

theorem aux557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 557 ↔ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 557 (by decide)]
  rfl

theorem aux559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 559 ↔ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 559 (by decide)]
  rfl

theorem aux561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 561 ↔ Paired.Projects G t A (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 561 (by decide)]
  rfl

theorem aux567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 567 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 567 (by decide)]
  rfl

theorem aux569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 569 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 569 (by decide)]
  rfl

theorem aux571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 571 ↔ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 571 (by decide)]
  rfl

theorem aux573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 573 ↔ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 573 (by decide)]
  rfl

theorem aux575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 575 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 575 (by decide)]
  rfl

theorem aux577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 577 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 577 (by decide)]
  rfl

theorem aux583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 583 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 583 (by decide)]
  rfl

theorem aux585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 585 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 585 (by decide)]
  rfl

theorem aux587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 587 ↔ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 587 (by decide)]
  rfl

theorem aux589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 589 ↔ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 589 (by decide)]
  rfl

theorem aux591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 591 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 591 (by decide)]
  rfl

theorem aux593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 593 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 593 (by decide)]
  rfl

theorem aux599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 599 ↔ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 599 (by decide)]
  rfl

theorem aux601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 601 ↔ Paired.Projects G t A (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 601 (by decide)]
  rfl

theorem aux603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 603 ↔ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 603 (by decide)]
  rfl

theorem aux605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 605 ↔ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 605 (by decide)]
  rfl

theorem aux607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 607 ↔ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 607 (by decide)]
  rfl

theorem aux609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 609 ↔ Paired.Projects G t A (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 609 (by decide)]
  rfl

theorem aux619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 619 ↔ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 619 (by decide)]
  rfl

theorem aux621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 621 ↔ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 621 (by decide)]
  rfl

theorem aux657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 657 ↔ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 657 (by decide)]
  rfl

theorem aux659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 659 ↔ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 659 (by decide)]
  rfl

theorem aux661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 661 ↔ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 661 (by decide)]
  rfl

theorem aux663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 663 ↔ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 663 (by decide)]
  rfl

theorem aux665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 665 ↔ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 665 (by decide)]
  rfl

theorem aux667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 667 ↔ Paired.Projects G t A (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 667 (by decide)]
  rfl

theorem aux673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 673 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 673 (by decide)]
  rfl

theorem aux675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 675 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 675 (by decide)]
  rfl

theorem aux677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 677 ↔ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 677 (by decide)]
  rfl

theorem aux679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 679 ↔ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 679 (by decide)]
  rfl

theorem aux681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 681 ↔ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 681 (by decide)]
  rfl

theorem aux683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 683 ↔ Paired.Projects G t A (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 683 (by decide)]
  rfl

theorem aux687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 687 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 687 (by decide)]
  rfl

theorem aux699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 699 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 699 (by decide)]
  rfl

theorem aux701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 701 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 701 (by decide)]
  rfl

theorem aux703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 703 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 703 (by decide)]
  rfl

theorem aux705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 705 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 705 (by decide)]
  rfl

theorem aux707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 707 ↔ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 707 (by decide)]
  rfl

theorem aux709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 709 ↔ Paired.Projects G t A (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 709 (by decide)]
  rfl

theorem aux753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 753 ↔ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 753 (by decide)]
  rfl

theorem aux755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 755 ↔ Paired.Projects G t A (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 755 (by decide)]
  rfl

theorem aux757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 757 ↔ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 757 (by decide)]
  rfl

theorem aux759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 759 ↔ Paired.Projects G t A (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 759 (by decide)]
  rfl

theorem aux763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 763 ↔ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 763 (by decide)]
  rfl

theorem aux765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 765 ↔ Paired.Projects G t A (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 765 (by decide)]
  rfl

theorem aux769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 769 ↔ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 769 (by decide)]
  rfl

theorem aux771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 771 ↔ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 771 (by decide)]
  rfl

theorem aux775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 775 ↔ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 775 (by decide)]
  rfl

theorem aux777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 777 ↔ Paired.Projects G t A (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 777 (by decide)]
  rfl

theorem aux779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 779 ↔ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 779 (by decide)]
  rfl

theorem aux781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 781 ↔ Paired.Projects G t A (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 781 (by decide)]
  rfl

theorem aux785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 785 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 785 (by decide)]
  rfl

theorem aux787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 787 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 787 (by decide)]
  rfl

theorem aux791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 791 ↔ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 791 (by decide)]
  rfl

theorem aux793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 793 ↔ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 793 (by decide)]
  rfl

theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ Paired.Projects G t A (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ Paired.Projects G t A (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ Paired.Projects G t A (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

theorem aux853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 853 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 853 (by decide)]
  rfl

theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

theorem aux957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 957 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 957 (by decide)]
  rfl

theorem aux959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 959 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 959 (by decide)]
  rfl

theorem aux961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 961 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 961 (by decide)]
  rfl

theorem aux963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 963 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 963 (by decide)]
  rfl

theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

theorem aux967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 967 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 967 (by decide)]
  rfl

theorem aux969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 969 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 969 (by decide)]
  rfl

theorem aux971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 971 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 971 (by decide)]
  rfl

theorem aux973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 973 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 973 (by decide)]
  rfl

theorem aux975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 975 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 975 (by decide)]
  rfl

theorem aux977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 977 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 977 (by decide)]
  rfl

theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

theorem aux985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 985 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 985 (by decide)]
  rfl

theorem aux987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 987 ↔ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 987 (by decide)]
  rfl

theorem aux988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 988 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 988 (by decide)]
  rfl

theorem aux989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 989 ↔ Paired.Projects G t A (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 989 (by decide)]
  rfl

theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

theorem aux993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 993 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 993 (by decide)]
  rfl

theorem aux994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 994 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 994 (by decide)]
  rfl

theorem aux995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 995 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 995 (by decide)]
  rfl

theorem aux997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 997 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 997 (by decide)]
  rfl

theorem aux999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 999 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 999 (by decide)]
  rfl

theorem aux1000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1000 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1000 (by decide)]
  rfl

theorem aux1001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1001 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1001 (by decide)]
  rfl

theorem aux1003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1003 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1003 (by decide)]
  rfl

theorem aux1005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1005 ↔ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1005 (by decide)]
  rfl

theorem aux1006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1006 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1006 (by decide)]
  rfl

theorem aux1007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1007 ↔ Paired.Projects G t A (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1007 (by decide)]
  rfl

theorem aux1009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1009 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1009 (by decide)]
  rfl

theorem aux1011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1011 ↔ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1011 (by decide)]
  rfl

theorem aux1012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1012 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1012 (by decide)]
  rfl

theorem aux1013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1013 ↔ Paired.Projects G t A (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1013 (by decide)]
  rfl

theorem aux1015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1015 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1015 (by decide)]
  rfl

theorem aux1017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1017 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1017 (by decide)]
  rfl

theorem aux1018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1018 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 2]) pair_0 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1018 (by decide)]
  rfl

theorem aux1019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1019 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1019 (by decide)]
  rfl

theorem aux1105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1105 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1105 (by decide)]
  rfl

theorem aux1107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1107 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1107 (by decide)]
  rfl

theorem aux1109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1109 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1109 (by decide)]
  rfl

theorem aux1111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1111 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1111 (by decide)]
  rfl

theorem aux1113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1113 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1113 (by decide)]
  rfl

theorem aux1115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1115 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1115 (by decide)]
  rfl

theorem aux1117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1117 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1117 (by decide)]
  rfl

theorem aux1119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1119 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1119 (by decide)]
  rfl

theorem aux1121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1121 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1121 (by decide)]
  rfl

theorem aux1123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1123 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1123 (by decide)]
  rfl

theorem aux1125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1125 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1125 (by decide)]
  rfl

theorem aux1127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1127 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1127 (by decide)]
  rfl

theorem aux1129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1129 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1129 (by decide)]
  rfl

theorem aux1131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1131 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1131 (by decide)]
  rfl

theorem aux1133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1133 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1133 (by decide)]
  rfl

theorem aux1135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1135 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1135 (by decide)]
  rfl

theorem aux1137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1137 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1137 (by decide)]
  rfl

theorem aux1139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1139 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1139 (by decide)]
  rfl

theorem aux1141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1141 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1141 (by decide)]
  rfl

theorem aux1143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1143 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1143 (by decide)]
  rfl

theorem aux1145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1145 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1145 (by decide)]
  rfl

theorem aux1147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1147 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1147 (by decide)]
  rfl

theorem aux1149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1149 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1149 (by decide)]
  rfl

theorem aux1151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1151 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1151 (by decide)]
  rfl

theorem aux1153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1153 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1153 (by decide)]
  rfl

theorem aux1155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1155 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1155 (by decide)]
  rfl

theorem aux1157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1157 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1157 (by decide)]
  rfl

theorem aux1159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1159 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_1 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1159 (by decide)]
  rfl

theorem aux1177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1177 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1177 (by decide)]
  rfl

theorem aux1178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1178 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1178 (by decide)]
  rfl

theorem aux1179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1179 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1179 (by decide)]
  rfl

theorem aux1180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1180 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1180 (by decide)]
  rfl

theorem aux1181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1181 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1181 (by decide)]
  rfl

theorem aux1182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1182 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1182 (by decide)]
  rfl

theorem aux1183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1183 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1183 (by decide)]
  rfl

theorem aux1184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1184 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1184 (by decide)]
  rfl

theorem aux1185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1185 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1185 (by decide)]
  rfl

theorem aux1186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1186 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1186 (by decide)]
  rfl

theorem aux1187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1187 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1187 (by decide)]
  rfl

theorem aux1188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1188 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1188 (by decide)]
  rfl

theorem aux1189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1189 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1189 (by decide)]
  rfl

theorem aux1190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1190 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1190 (by decide)]
  rfl

theorem aux1191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1191 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1191 (by decide)]
  rfl

theorem aux1192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1192 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1192 (by decide)]
  rfl

theorem aux1193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1193 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1193 (by decide)]
  rfl

theorem aux1194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1194 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1194 (by decide)]
  rfl

theorem aux1195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1195 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1195 (by decide)]
  rfl

theorem aux1196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1196 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1196 (by decide)]
  rfl

theorem aux1197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1197 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1197 (by decide)]
  rfl

theorem aux1198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1198 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1198 (by decide)]
  rfl

theorem aux1199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1199 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1199 (by decide)]
  rfl

theorem aux1200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1200 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1200 (by decide)]
  rfl

theorem aux1201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1201 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1201 (by decide)]
  rfl

theorem aux1202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1202 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1202 (by decide)]
  rfl

theorem aux1203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1203 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1203 (by decide)]
  rfl

theorem aux1204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1204 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1204 (by decide)]
  rfl

theorem aux1205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1205 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1205 (by decide)]
  rfl

theorem aux1206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1206 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1206 (by decide)]
  rfl

theorem aux1207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1207 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1207 (by decide)]
  rfl

theorem aux1208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1208 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1208 (by decide)]
  rfl

theorem aux1209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1209 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1209 (by decide)]
  rfl

theorem aux1210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1210 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1210 (by decide)]
  rfl

theorem aux1211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1211 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1211 (by decide)]
  rfl

theorem aux1212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1212 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1212 (by decide)]
  rfl

theorem aux1213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1213 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1213 (by decide)]
  rfl

theorem aux1214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1214 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1214 (by decide)]
  rfl

theorem aux1215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1215 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1215 (by decide)]
  rfl

theorem aux1216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1216 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1216 (by decide)]
  rfl

theorem aux1217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1217 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1217 (by decide)]
  rfl

theorem aux1218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1218 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1218 (by decide)]
  rfl

theorem aux1219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1219 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1219 (by decide)]
  rfl

theorem aux1220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1220 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1220 (by decide)]
  rfl

theorem aux1221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1221 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1221 (by decide)]
  rfl

theorem aux1222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1222 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1222 (by decide)]
  rfl

theorem aux1223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1223 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1223 (by decide)]
  rfl

theorem aux1224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1224 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1224 (by decide)]
  rfl

theorem aux1225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1225 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1225 (by decide)]
  rfl

theorem aux1226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1226 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1226 (by decide)]
  rfl

theorem aux1227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1227 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1227 (by decide)]
  rfl

theorem aux1228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1228 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1228 (by decide)]
  rfl

theorem aux1229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1229 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1229 (by decide)]
  rfl

theorem aux1230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1230 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1230 (by decide)]
  rfl

theorem aux1231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1231 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1231 (by decide)]
  rfl

theorem aux1232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1232 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1232 (by decide)]
  rfl

theorem aux1233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1233 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1233 (by decide)]
  rfl

theorem aux1234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1234 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1234 (by decide)]
  rfl

theorem aux1235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1235 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1235 (by decide)]
  rfl

theorem aux1236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1236 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1236 (by decide)]
  rfl

theorem aux1237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1237 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1237 (by decide)]
  rfl

theorem aux1238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1238 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1238 (by decide)]
  rfl

theorem aux1239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1239 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1239 (by decide)]
  rfl

theorem aux1240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1240 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1240 (by decide)]
  rfl

theorem aux1241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1241 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1241 (by decide)]
  rfl

theorem aux1242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1242 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1242 (by decide)]
  rfl

theorem aux1243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1243 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1243 (by decide)]
  rfl

theorem aux1244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1244 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1244 (by decide)]
  rfl

theorem aux1245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1245 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1245 (by decide)]
  rfl

theorem aux1246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1246 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1246 (by decide)]
  rfl

theorem aux1247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1247 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1247 (by decide)]
  rfl

theorem aux1248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1248 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1248 (by decide)]
  rfl

theorem aux1249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1249 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1249 (by decide)]
  rfl

theorem aux1250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1250 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1250 (by decide)]
  rfl

theorem aux1251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1251 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1251 (by decide)]
  rfl

theorem aux1252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1252 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1252 (by decide)]
  rfl

theorem aux1253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1253 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1253 (by decide)]
  rfl

theorem aux1254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1254 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1254 (by decide)]
  rfl

theorem aux1255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1255 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1255 (by decide)]
  rfl

theorem aux1256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1256 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1256 (by decide)]
  rfl

theorem aux1257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1257 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1257 (by decide)]
  rfl

theorem aux1258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1258 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1258 (by decide)]
  rfl

theorem aux1259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1259 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1259 (by decide)]
  rfl

theorem aux1260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1260 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1260 (by decide)]
  rfl

theorem aux1261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1261 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1261 (by decide)]
  rfl

theorem aux1262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1262 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1262 (by decide)]
  rfl

theorem aux1263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1263 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1263 (by decide)]
  rfl

theorem aux1264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1264 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1264 (by decide)]
  rfl

theorem aux1265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1265 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1265 (by decide)]
  rfl

theorem aux1266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1266 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1266 (by decide)]
  rfl

theorem aux1267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1267 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1267 (by decide)]
  rfl

theorem aux1268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1268 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1268 (by decide)]
  rfl

theorem aux1269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1269 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1269 (by decide)]
  rfl

theorem aux1270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1270 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1270 (by decide)]
  rfl

theorem aux1271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1271 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1271 (by decide)]
  rfl

theorem aux1272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1272 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1272 (by decide)]
  rfl

theorem aux1273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1273 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1273 (by decide)]
  rfl

theorem aux1274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1274 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 0, 3]) pair_2 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1274 (by decide)]
  rfl

theorem aux1373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1373 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1373 (by decide)]
  rfl

theorem aux1374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1374 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1374 (by decide)]
  rfl

theorem aux1375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1375 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1375 (by decide)]
  rfl

theorem aux1376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1376 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1376 (by decide)]
  rfl

theorem aux1377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1377 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1377 (by decide)]
  rfl

theorem aux1378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1378 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1378 (by decide)]
  rfl

theorem aux1379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1379 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1379 (by decide)]
  rfl

theorem aux1380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1380 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1380 (by decide)]
  rfl

theorem aux1381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1381 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1381 (by decide)]
  rfl

theorem aux1382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1382 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1382 (by decide)]
  rfl

theorem aux1383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1383 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1383 (by decide)]
  rfl

theorem aux1384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1384 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1384 (by decide)]
  rfl

theorem aux1385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1385 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1385 (by decide)]
  rfl

theorem aux1386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1386 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1386 (by decide)]
  rfl

theorem aux1387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1387 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1387 (by decide)]
  rfl

theorem aux1388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1388 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1388 (by decide)]
  rfl

theorem aux1389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1389 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1389 (by decide)]
  rfl

theorem aux1390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1390 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1390 (by decide)]
  rfl

theorem aux1391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1391 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1391 (by decide)]
  rfl

theorem aux1392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1392 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1392 (by decide)]
  rfl

theorem aux1393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1393 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1393 (by decide)]
  rfl

theorem aux1394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1394 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1394 (by decide)]
  rfl

theorem aux1395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1395 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1395 (by decide)]
  rfl

theorem aux1396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1396 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1396 (by decide)]
  rfl

theorem aux1397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1397 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1397 (by decide)]
  rfl

theorem aux1398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1398 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1398 (by decide)]
  rfl

theorem aux1399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1399 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1399 (by decide)]
  rfl

theorem aux1400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1400 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1400 (by decide)]
  rfl

theorem aux1401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1401 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1401 (by decide)]
  rfl

theorem aux1402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1402 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1402 (by decide)]
  rfl

theorem aux1403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1403 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1403 (by decide)]
  rfl

theorem aux1404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1404 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1404 (by decide)]
  rfl

theorem aux1405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1405 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1405 (by decide)]
  rfl

theorem aux1406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1406 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1406 (by decide)]
  rfl

theorem aux1407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1407 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1407 (by decide)]
  rfl

theorem aux1408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1408 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1408 (by decide)]
  rfl

theorem aux1409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1409 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1409 (by decide)]
  rfl

theorem aux1410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1410 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1410 (by decide)]
  rfl

theorem aux1411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1411 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1411 (by decide)]
  rfl

theorem aux1412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1412 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1412 (by decide)]
  rfl

theorem aux1413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1413 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1413 (by decide)]
  rfl

theorem aux1414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1414 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1414 (by decide)]
  rfl

theorem aux1416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1416 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1416 (by decide)]
  rfl

theorem aux1418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1418 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1418 (by decide)]
  rfl

theorem aux1419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1419 ↔ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1419 (by decide)]
  rfl

theorem aux1420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1420 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1420 (by decide)]
  rfl

theorem aux1421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1421 ↔ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1421 (by decide)]
  rfl

theorem aux1422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1422 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1422 (by decide)]
  rfl

theorem aux1423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1423 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1423 (by decide)]
  rfl

theorem aux1424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1424 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1424 (by decide)]
  rfl

theorem aux1425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1425 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1425 (by decide)]
  rfl

theorem aux1426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1426 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1426 (by decide)]
  rfl

theorem aux1427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1427 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1427 (by decide)]
  rfl

theorem aux1428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1428 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1428 (by decide)]
  rfl

theorem aux1429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1429 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1429 (by decide)]
  rfl

theorem aux1430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1430 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1430 (by decide)]
  rfl

theorem aux1431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1431 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1431 (by decide)]
  rfl

theorem aux1432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1432 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1432 (by decide)]
  rfl

theorem aux1433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1433 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1433 (by decide)]
  rfl

theorem aux1434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1434 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1434 (by decide)]
  rfl

theorem aux1435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1435 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1435 (by decide)]
  rfl

theorem aux1436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1436 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1436 (by decide)]
  rfl

theorem aux1437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1437 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1437 (by decide)]
  rfl

theorem aux1438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1438 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1438 (by decide)]
  rfl

theorem aux1439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1439 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1439 (by decide)]
  rfl

theorem aux1440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1440 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1440 (by decide)]
  rfl

theorem aux1441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1441 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1441 (by decide)]
  rfl

theorem aux1442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1442 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1442 (by decide)]
  rfl

theorem aux1519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1519 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1519 (by decide)]
  rfl

theorem aux1521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1521 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1521 (by decide)]
  rfl

theorem aux1523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1523 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1523 (by decide)]
  rfl

theorem aux1525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1525 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1525 (by decide)]
  rfl

theorem aux1529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1529 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1529 (by decide)]
  rfl

theorem aux1531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1531 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1531 (by decide)]
  rfl

theorem aux1539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1539 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1539 (by decide)]
  rfl

theorem aux1541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1541 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1541 (by decide)]
  rfl

theorem aux1543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1543 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1543 (by decide)]
  rfl

theorem aux1545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1545 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1545 (by decide)]
  rfl

theorem aux1549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1549 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1549 (by decide)]
  rfl

theorem aux1551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1551 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1551 (by decide)]
  rfl

theorem aux1559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1559 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1559 (by decide)]
  rfl

theorem aux1561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1561 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1561 (by decide)]
  rfl

theorem aux1563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1563 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1563 (by decide)]
  rfl

theorem aux1565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1565 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1565 (by decide)]
  rfl

theorem aux1567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1567 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1567 (by decide)]
  rfl

theorem aux1569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1569 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1569 (by decide)]
  rfl

theorem aux1571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1571 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1571 (by decide)]
  rfl

theorem aux1573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1573 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1573 (by decide)]
  rfl

theorem aux1651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1651 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1651 (by decide)]
  rfl

theorem aux1652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1652 (by decide)]
  rfl

theorem aux1653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1653 (by decide)]
  rfl

theorem aux1654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1654 (by decide)]
  rfl

theorem aux1655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1655 (by decide)]
  rfl

theorem aux1656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1656 (by decide)]
  rfl

theorem aux1657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1657 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1657 (by decide)]
  rfl

theorem aux1658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1658 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1658 (by decide)]
  rfl

theorem aux1659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1659 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1659 (by decide)]
  rfl

theorem aux1660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1660 (by decide)]
  rfl

theorem aux1661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1661 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1661 (by decide)]
  rfl

theorem aux1662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1662 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1662 (by decide)]
  rfl

theorem aux1663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1663 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1663 (by decide)]
  rfl

theorem aux1664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1664 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1664 (by decide)]
  rfl

theorem aux1665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1665 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1665 (by decide)]
  rfl

theorem aux1666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1666 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1666 (by decide)]
  rfl

theorem aux1667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1667 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1667 (by decide)]
  rfl

theorem aux1668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1668 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1668 (by decide)]
  rfl

theorem aux1669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1669 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1669 (by decide)]
  rfl

theorem aux1670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1670 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1670 (by decide)]
  rfl

theorem aux1671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1671 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1671 (by decide)]
  rfl

theorem aux1672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1672 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1672 (by decide)]
  rfl

theorem aux1673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1673 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1673 (by decide)]
  rfl

theorem aux1674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1674 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1674 (by decide)]
  rfl

theorem aux1675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1675 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1675 (by decide)]
  rfl

theorem aux1676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1676 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1676 (by decide)]
  rfl

theorem aux1677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1677 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1677 (by decide)]
  rfl

theorem aux1678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1678 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1678 (by decide)]
  rfl

theorem aux1679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1679 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1679 (by decide)]
  rfl

theorem aux1680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1680 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1680 (by decide)]
  rfl

theorem aux1681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1681 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1681 (by decide)]
  rfl

theorem aux1682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1682 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1682 (by decide)]
  rfl

theorem aux1683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1683 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1683 (by decide)]
  rfl

theorem aux1684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1684 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1684 (by decide)]
  rfl

theorem aux1685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1685 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1685 (by decide)]
  rfl

theorem aux1686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1686 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1686 (by decide)]
  rfl

theorem aux1687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1687 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1687 (by decide)]
  rfl

theorem aux1688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1688 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1688 (by decide)]
  rfl

theorem aux1689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1689 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1689 (by decide)]
  rfl

theorem aux1690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1690 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1690 (by decide)]
  rfl

theorem aux1691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1691 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1691 (by decide)]
  rfl

theorem aux1692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1692 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1692 (by decide)]
  rfl

theorem aux1693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1693 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1693 (by decide)]
  rfl

theorem aux1694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1694 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1694 (by decide)]
  rfl

theorem aux1695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1695 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1695 (by decide)]
  rfl

theorem aux1696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1696 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1696 (by decide)]
  rfl

theorem aux1697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1697 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1697 (by decide)]
  rfl

theorem aux1698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1698 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1698 (by decide)]
  rfl

theorem aux1699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1699 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1699 (by decide)]
  rfl

theorem aux1700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1700 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1700 (by decide)]
  rfl

theorem aux1701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1701 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1701 (by decide)]
  rfl

theorem aux1702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1702 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1702 (by decide)]
  rfl

theorem aux1703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1703 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1703 (by decide)]
  rfl

theorem aux1704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1704 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1704 (by decide)]
  rfl

theorem aux1705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1705 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1705 (by decide)]
  rfl

theorem aux1706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1706 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1706 (by decide)]
  rfl

theorem aux1707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1707 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1707 (by decide)]
  rfl

theorem aux1708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1708 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1708 (by decide)]
  rfl

theorem aux1709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1709 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1709 (by decide)]
  rfl

theorem aux1710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1710 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1710 (by decide)]
  rfl

theorem aux1711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1711 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1711 (by decide)]
  rfl

theorem aux1712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1712 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1712 (by decide)]
  rfl

theorem aux1713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1713 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1713 (by decide)]
  rfl

theorem aux1714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1714 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1714 (by decide)]
  rfl

theorem aux1715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1715 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1715 (by decide)]
  rfl

theorem aux1716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1716 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1716 (by decide)]
  rfl

theorem aux1717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1717 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1717 (by decide)]
  rfl

theorem aux1718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1718 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1718 (by decide)]
  rfl

theorem aux1719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1719 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1719 (by decide)]
  rfl

theorem aux1720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1720 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1720 (by decide)]
  rfl

theorem aux1721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1721 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1721 (by decide)]
  rfl

theorem aux1722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1722 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1722 (by decide)]
  rfl

theorem aux1723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1723 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1723 (by decide)]
  rfl

theorem aux1724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1724 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1724 (by decide)]
  rfl

theorem aux1725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1725 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1725 (by decide)]
  rfl

theorem aux1726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1726 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1726 (by decide)]
  rfl

theorem aux1727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1727 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1727 (by decide)]
  rfl

theorem aux1728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1728 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1728 (by decide)]
  rfl

theorem aux1729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1729 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1729 (by decide)]
  rfl

theorem aux1730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1730 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1730 (by decide)]
  rfl

theorem aux1731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1731 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1731 (by decide)]
  rfl

theorem aux1732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1732 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1732 (by decide)]
  rfl

theorem aux1733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1733 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1733 (by decide)]
  rfl

theorem aux1734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1734 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1734 (by decide)]
  rfl

theorem aux1735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1735 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1735 (by decide)]
  rfl

theorem aux1736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1736 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1736 (by decide)]
  rfl

theorem aux1737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1737 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1737 (by decide)]
  rfl

theorem aux1738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1738 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1738 (by decide)]
  rfl

theorem aux1739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1739 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1739 (by decide)]
  rfl

theorem aux1740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1740 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1740 (by decide)]
  rfl

theorem aux1741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1741 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1741 (by decide)]
  rfl

theorem aux1742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1742 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1742 (by decide)]
  rfl

theorem aux1743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1743 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1743 (by decide)]
  rfl

theorem aux1744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1744 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1744 (by decide)]
  rfl

theorem aux1745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1745 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1745 (by decide)]
  rfl

theorem aux1746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1746 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1746 (by decide)]
  rfl

theorem aux1747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1747 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1747 (by decide)]
  rfl

theorem aux1748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1748 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1748 (by decide)]
  rfl

theorem aux1749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1749 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1749 (by decide)]
  rfl

theorem aux1750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1750 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1750 (by decide)]
  rfl

theorem aux1751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1751 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1751 (by decide)]
  rfl

theorem aux1752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1752 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1752 (by decide)]
  rfl

theorem aux1753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1753 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1753 (by decide)]
  rfl

theorem aux1754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1754 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1754 (by decide)]
  rfl

theorem aux1755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1755 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1755 (by decide)]
  rfl

theorem aux1756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1756 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1756 (by decide)]
  rfl

theorem aux1757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1757 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1757 (by decide)]
  rfl

theorem aux1758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1758 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1758 (by decide)]
  rfl

theorem aux1759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1759 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1759 (by decide)]
  rfl

theorem aux1760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1760 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1760 (by decide)]
  rfl

theorem aux1761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1761 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1761 (by decide)]
  rfl

theorem aux1762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1762 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 2, 3]) pair_5 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1762 (by decide)]
  rfl

theorem aux1895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1895 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1895 (by decide)]
  rfl

theorem aux1896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1896 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1896 (by decide)]
  rfl

theorem aux1897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1897 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1897 (by decide)]
  rfl

theorem aux1898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1898 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1898 (by decide)]
  rfl

theorem aux1899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1899 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1899 (by decide)]
  rfl

theorem aux1900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1900 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1900 (by decide)]
  rfl

theorem aux1901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1901 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1901 (by decide)]
  rfl

theorem aux1902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1902 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1902 (by decide)]
  rfl

theorem aux1903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1903 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1903 (by decide)]
  rfl

theorem aux1904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1904 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1904 (by decide)]
  rfl

theorem aux1905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1905 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1905 (by decide)]
  rfl

theorem aux1906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1906 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1906 (by decide)]
  rfl

theorem aux1907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1907 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1907 (by decide)]
  rfl

theorem aux1908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1908 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1908 (by decide)]
  rfl

theorem aux1909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1909 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1909 (by decide)]
  rfl

theorem aux1910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1910 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1910 (by decide)]
  rfl

theorem aux1911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1911 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1911 (by decide)]
  rfl

theorem aux1912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1912 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1912 (by decide)]
  rfl

theorem aux1913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1913 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1913 (by decide)]
  rfl

theorem aux1914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1914 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1914 (by decide)]
  rfl

theorem aux1915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1915 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1915 (by decide)]
  rfl

theorem aux1916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1916 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1916 (by decide)]
  rfl

theorem aux1917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1917 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1917 (by decide)]
  rfl

theorem aux1918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1918 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1918 (by decide)]
  rfl

theorem aux1919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1919 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1919 (by decide)]
  rfl

theorem aux1920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1920 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1920 (by decide)]
  rfl

theorem aux1921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1921 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1921 (by decide)]
  rfl

theorem aux1922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1922 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1922 (by decide)]
  rfl

theorem aux1923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1923 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1923 (by decide)]
  rfl

theorem aux1924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1924 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1924 (by decide)]
  rfl

theorem aux1925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1925 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1925 (by decide)]
  rfl

theorem aux1926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1926 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1926 (by decide)]
  rfl

theorem aux1927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1927 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1927 (by decide)]
  rfl

theorem aux1928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1928 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1928 (by decide)]
  rfl

theorem aux1929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1929 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1929 (by decide)]
  rfl

theorem aux1930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1930 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1930 (by decide)]
  rfl

theorem aux1931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1931 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1931 (by decide)]
  rfl

theorem aux1932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1932 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1932 (by decide)]
  rfl

theorem aux1933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1933 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1933 (by decide)]
  rfl

theorem aux1934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1934 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1934 (by decide)]
  rfl

theorem aux1935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1935 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1935 (by decide)]
  rfl

theorem aux1936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1936 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1936 (by decide)]
  rfl

theorem aux1937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1937 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1937 (by decide)]
  rfl

theorem aux1938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1938 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1938 (by decide)]
  rfl

theorem aux1939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1939 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1939 (by decide)]
  rfl

theorem aux1940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1940 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1940 (by decide)]
  rfl

theorem aux1941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1941 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1941 (by decide)]
  rfl

theorem aux1942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1942 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1942 (by decide)]
  rfl

theorem aux1943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1943 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1943 (by decide)]
  rfl

theorem aux1944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1944 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1944 (by decide)]
  rfl

theorem aux1945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1945 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1945 (by decide)]
  rfl

theorem aux1946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1946 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1946 (by decide)]
  rfl

theorem aux1947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1947 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1947 (by decide)]
  rfl

theorem aux1948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1948 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1948 (by decide)]
  rfl

theorem aux1949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1949 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1949 (by decide)]
  rfl

theorem aux1950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1950 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1950 (by decide)]
  rfl

theorem aux1953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1953 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1953 (by decide)]
  rfl

theorem aux1954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1954 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1954 (by decide)]
  rfl

theorem aux1955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1955 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1955 (by decide)]
  rfl

theorem aux1956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1956 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1956 (by decide)]
  rfl

theorem aux1957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1957 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1957 (by decide)]
  rfl

theorem aux1958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1958 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1958 (by decide)]
  rfl

theorem aux1959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1959 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1959 (by decide)]
  rfl

theorem aux1960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1960 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1960 (by decide)]
  rfl

theorem aux1961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1961 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1961 (by decide)]
  rfl

theorem aux1962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1962 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1962 (by decide)]
  rfl

theorem aux1963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1963 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1963 (by decide)]
  rfl

theorem aux1964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1964 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1964 (by decide)]
  rfl

theorem aux1965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1965 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1965 (by decide)]
  rfl

theorem aux1966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1966 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1966 (by decide)]
  rfl

theorem aux1967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1967 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1967 (by decide)]
  rfl

theorem aux1968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1968 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1968 (by decide)]
  rfl

theorem aux1969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1969 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1969 (by decide)]
  rfl

theorem aux1970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1970 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1970 (by decide)]
  rfl

theorem aux1971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1971 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1971 (by decide)]
  rfl

theorem aux1972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1972 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1972 (by decide)]
  rfl

theorem aux1973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1973 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1973 (by decide)]
  rfl

theorem aux1974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1974 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1974 (by decide)]
  rfl

theorem aux1975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1975 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1975 (by decide)]
  rfl

theorem aux1976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1976 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1976 (by decide)]
  rfl

theorem aux1977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1977 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1977 (by decide)]
  rfl

theorem aux1978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1978 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1978 (by decide)]
  rfl

theorem aux1979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1979 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1979 (by decide)]
  rfl

theorem aux1980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1980 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1980 (by decide)]
  rfl

theorem aux1981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1981 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1981 (by decide)]
  rfl

theorem aux1982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1982 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1982 (by decide)]
  rfl

theorem aux1983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1983 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1983 (by decide)]
  rfl

theorem aux1984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1984 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1984 (by decide)]
  rfl

theorem aux1985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1985 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1985 (by decide)]
  rfl

theorem aux1986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1986 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1986 (by decide)]
  rfl

theorem aux1987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1987 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1987 (by decide)]
  rfl

theorem aux1988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1988 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1988 (by decide)]
  rfl

theorem aux1989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1989 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1989 (by decide)]
  rfl

theorem aux1990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1990 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1990 (by decide)]
  rfl

theorem aux1991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1991 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1991 (by decide)]
  rfl

theorem aux1992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1992 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1992 (by decide)]
  rfl

theorem aux1993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1993 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1993 (by decide)]
  rfl

theorem aux1994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1994 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1994 (by decide)]
  rfl

theorem aux1995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1995 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1995 (by decide)]
  rfl

theorem aux1996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1996 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1996 (by decide)]
  rfl

theorem aux1997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1997 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1997 (by decide)]
  rfl

theorem aux1998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1998 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1998 (by decide)]
  rfl

theorem aux1999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1999 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 1999 (by decide)]
  rfl

theorem aux2000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2000 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2000 (by decide)]
  rfl

theorem aux2001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2001 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2001 (by decide)]
  rfl

theorem aux2002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2002 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2002 (by decide)]
  rfl

theorem aux2003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2003 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2003 (by decide)]
  rfl

theorem aux2004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2004 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2004 (by decide)]
  rfl

theorem aux2005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2005 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2005 (by decide)]
  rfl

theorem aux2006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2006 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2006 (by decide)]
  rfl

theorem aux2007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2007 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2007 (by decide)]
  rfl

theorem aux2008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2008 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2008 (by decide)]
  rfl

theorem aux2009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2009 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2009 (by decide)]
  rfl

theorem aux2010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2010 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2010 (by decide)]
  rfl

theorem aux2011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2011 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2011 (by decide)]
  rfl

theorem aux2012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2012 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2012 (by decide)]
  rfl

theorem aux2013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2013 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2013 (by decide)]
  rfl

theorem aux2014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2014 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2014 (by decide)]
  rfl

theorem aux2015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2015 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2015 (by decide)]
  rfl

theorem aux2016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2016 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2016 (by decide)]
  rfl

theorem aux2017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2017 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2017 (by decide)]
  rfl

theorem aux2018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2018 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2018 (by decide)]
  rfl

theorem aux2019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2019 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2019 (by decide)]
  rfl

theorem aux2020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2020 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2020 (by decide)]
  rfl

theorem aux2021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2021 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2021 (by decide)]
  rfl

theorem aux2022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2022 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2022 (by decide)]
  rfl

theorem aux2023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2023 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2023 (by decide)]
  rfl

theorem aux2024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2024 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2024 (by decide)]
  rfl

theorem aux2025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2025 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2025 (by decide)]
  rfl

theorem aux2026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2026 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2026 (by decide)]
  rfl

theorem aux2027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2027 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2027 (by decide)]
  rfl

theorem aux2028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2028 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2028 (by decide)]
  rfl

theorem aux2029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2029 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2029 (by decide)]
  rfl

theorem aux2030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2030 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2030 (by decide)]
  rfl

theorem aux2031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2031 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2031 (by decide)]
  rfl

theorem aux2032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2032 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2032 (by decide)]
  rfl

theorem aux2033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2033 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2033 (by decide)]
  rfl

theorem aux2034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2034 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2034 (by decide)]
  rfl

theorem aux2035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2035 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2035 (by decide)]
  rfl

theorem aux2036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2036 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2036 (by decide)]
  rfl

theorem aux2037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2037 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2037 (by decide)]
  rfl

theorem aux2038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2038 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2038 (by decide)]
  rfl

theorem aux2039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2039 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2039 (by decide)]
  rfl

theorem aux2040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2040 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2040 (by decide)]
  rfl

theorem aux2041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2041 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2041 (by decide)]
  rfl

theorem aux2042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2042 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2042 (by decide)]
  rfl

theorem aux2043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2043 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2043 (by decide)]
  rfl

theorem aux2044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2044 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2044 (by decide)]
  rfl

theorem aux2045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2045 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2045 (by decide)]
  rfl

theorem aux2046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2046 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2046 (by decide)]
  rfl

theorem aux2047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2047 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2047 (by decide)]
  rfl

theorem aux2048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2048 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2048 (by decide)]
  rfl

theorem aux2049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2049 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2049 (by decide)]
  rfl

theorem aux2050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2050 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 1]) pair_6 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2050 (by decide)]
  rfl

theorem aux2137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2137 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2137 (by decide)]
  rfl

theorem aux2138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2138 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2138 (by decide)]
  rfl

theorem aux2139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2139 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2139 (by decide)]
  rfl

theorem aux2140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2140 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2140 (by decide)]
  rfl

theorem aux2141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2141 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2141 (by decide)]
  rfl

theorem aux2142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2142 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2142 (by decide)]
  rfl

theorem aux2143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2143 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2143 (by decide)]
  rfl

theorem aux2144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2144 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2144 (by decide)]
  rfl

theorem aux2145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2145 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2145 (by decide)]
  rfl

theorem aux2146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2146 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2146 (by decide)]
  rfl

theorem aux2147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2147 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2147 (by decide)]
  rfl

theorem aux2148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2148 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2148 (by decide)]
  rfl

theorem aux2149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2149 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2149 (by decide)]
  rfl

theorem aux2150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2150 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2150 (by decide)]
  rfl

theorem aux2151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2151 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2151 (by decide)]
  rfl

theorem aux2152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2152 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2152 (by decide)]
  rfl

theorem aux2153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2153 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2153 (by decide)]
  rfl

theorem aux2154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2154 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2154 (by decide)]
  rfl

theorem aux2155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2155 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2155 (by decide)]
  rfl

theorem aux2156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2156 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2156 (by decide)]
  rfl

theorem aux2157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2157 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2157 (by decide)]
  rfl

theorem aux2158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2158 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2158 (by decide)]
  rfl

theorem aux2159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2159 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2159 (by decide)]
  rfl

theorem aux2160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2160 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2160 (by decide)]
  rfl

theorem aux2161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2161 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2161 (by decide)]
  rfl

theorem aux2162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2162 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2162 (by decide)]
  rfl

theorem aux2163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2163 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2163 (by decide)]
  rfl

theorem aux2164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2164 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2164 (by decide)]
  rfl

theorem aux2165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2165 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2165 (by decide)]
  rfl

theorem aux2166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2166 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2166 (by decide)]
  rfl

theorem aux2167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2167 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2167 (by decide)]
  rfl

theorem aux2168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2168 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2168 (by decide)]
  rfl

theorem aux2169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2169 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2169 (by decide)]
  rfl

theorem aux2170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2170 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2170 (by decide)]
  rfl

theorem aux2171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2171 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2171 (by decide)]
  rfl

theorem aux2172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2172 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2172 (by decide)]
  rfl

theorem aux2173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2173 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2173 (by decide)]
  rfl

theorem aux2174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2174 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2174 (by decide)]
  rfl

theorem aux2175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2175 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2175 (by decide)]
  rfl

theorem aux2176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2176 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2176 (by decide)]
  rfl

theorem aux2177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2177 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2177 (by decide)]
  rfl

theorem aux2178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2178 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2178 (by decide)]
  rfl

theorem aux2179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2179 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2179 (by decide)]
  rfl

theorem aux2180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2180 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2180 (by decide)]
  rfl

theorem aux2181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2181 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2181 (by decide)]
  rfl

theorem aux2182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2182 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2182 (by decide)]
  rfl

theorem aux2183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2183 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2183 (by decide)]
  rfl

theorem aux2184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2184 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2184 (by decide)]
  rfl

theorem aux2185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2185 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2185 (by decide)]
  rfl

theorem aux2186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2186 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2186 (by decide)]
  rfl

theorem aux2187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2187 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2187 (by decide)]
  rfl

theorem aux2188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2188 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2188 (by decide)]
  rfl

theorem aux2189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2189 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2189 (by decide)]
  rfl

theorem aux2190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2190 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2190 (by decide)]
  rfl

theorem aux2191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2191 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2191 (by decide)]
  rfl

theorem aux2192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2192 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2192 (by decide)]
  rfl

theorem aux2222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2222 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2222 (by decide)]
  rfl

theorem aux2224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2224 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2224 (by decide)]
  rfl

theorem aux2226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2226 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2226 (by decide)]
  rfl

theorem aux2228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2228 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2228 (by decide)]
  rfl

theorem aux2230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2230 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2230 (by decide)]
  rfl

theorem aux2232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2232 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2232 (by decide)]
  rfl

theorem aux2234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2234 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2234 (by decide)]
  rfl

theorem aux2236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2236 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2236 (by decide)]
  rfl

theorem aux2238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2238 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2238 (by decide)]
  rfl

theorem aux2240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2240 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2240 (by decide)]
  rfl

theorem aux2242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2242 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2242 (by decide)]
  rfl

theorem aux2244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2244 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2244 (by decide)]
  rfl

theorem aux2246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2246 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2246 (by decide)]
  rfl

theorem aux2248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2248 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2248 (by decide)]
  rfl

theorem aux2250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2250 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2250 (by decide)]
  rfl

theorem aux2252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2252 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2252 (by decide)]
  rfl

theorem aux2254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2254 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2254 (by decide)]
  rfl

theorem aux2256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2256 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2256 (by decide)]
  rfl

theorem aux2258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2258 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2258 (by decide)]
  rfl

theorem aux2260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2260 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2260 (by decide)]
  rfl

theorem aux2262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2262 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2262 (by decide)]
  rfl

theorem aux2264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2264 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2264 (by decide)]
  rfl

theorem aux2266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2266 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2266 (by decide)]
  rfl

theorem aux2268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2268 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2268 (by decide)]
  rfl

theorem aux2270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2270 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2270 (by decide)]
  rfl

theorem aux2272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2272 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2272 (by decide)]
  rfl

theorem aux2274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2274 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2274 (by decide)]
  rfl

theorem aux2276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2276 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 2]) pair_8 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2276 (by decide)]
  rfl

theorem aux2311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2311 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2311 (by decide)]
  rfl

theorem aux2312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2312 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2312 (by decide)]
  rfl

theorem aux2313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2313 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2313 (by decide)]
  rfl

theorem aux2314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2314 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2314 (by decide)]
  rfl

theorem aux2315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2315 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2315 (by decide)]
  rfl

theorem aux2316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2316 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2316 (by decide)]
  rfl

theorem aux2317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2317 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2317 (by decide)]
  rfl

theorem aux2318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2318 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2318 (by decide)]
  rfl

theorem aux2319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2319 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2319 (by decide)]
  rfl

theorem aux2320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2320 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2320 (by decide)]
  rfl

theorem aux2321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2321 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2321 (by decide)]
  rfl

theorem aux2322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2322 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2322 (by decide)]
  rfl

theorem aux2323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2323 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2323 (by decide)]
  rfl

theorem aux2324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2324 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2324 (by decide)]
  rfl

theorem aux2325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2325 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2325 (by decide)]
  rfl

theorem aux2326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2326 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2326 (by decide)]
  rfl

theorem aux2327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2327 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2327 (by decide)]
  rfl

theorem aux2328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2328 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2328 (by decide)]
  rfl

theorem aux2329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2329 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2329 (by decide)]
  rfl

theorem aux2330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2330 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2330 (by decide)]
  rfl

theorem aux2331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2331 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2331 (by decide)]
  rfl

theorem aux2332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2332 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2332 (by decide)]
  rfl

theorem aux2333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2333 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2333 (by decide)]
  rfl

theorem aux2334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2334 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2334 (by decide)]
  rfl

theorem aux2335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2335 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2335 (by decide)]
  rfl

theorem aux2336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2336 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2336 (by decide)]
  rfl

theorem aux2337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2337 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2337 (by decide)]
  rfl

theorem aux2338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2338 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2338 (by decide)]
  rfl

theorem aux2339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2339 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2339 (by decide)]
  rfl

theorem aux2340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2340 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2340 (by decide)]
  rfl

theorem aux2341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2341 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2341 (by decide)]
  rfl

theorem aux2342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2342 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2342 (by decide)]
  rfl

theorem aux2343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2343 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2343 (by decide)]
  rfl

theorem aux2344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2344 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2344 (by decide)]
  rfl

theorem aux2345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2345 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2345 (by decide)]
  rfl

theorem aux2346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2346 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2346 (by decide)]
  rfl

theorem aux2347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2347 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2347 (by decide)]
  rfl

theorem aux2348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2348 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2348 (by decide)]
  rfl

theorem aux2349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2349 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2349 (by decide)]
  rfl

theorem aux2350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2350 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2350 (by decide)]
  rfl

theorem aux2351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2351 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2351 (by decide)]
  rfl

theorem aux2352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2352 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2352 (by decide)]
  rfl

theorem aux2353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2353 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2353 (by decide)]
  rfl

theorem aux2354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2354 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2354 (by decide)]
  rfl

theorem aux2355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2355 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2355 (by decide)]
  rfl

theorem aux2356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2356 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2356 (by decide)]
  rfl

theorem aux2357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2357 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2357 (by decide)]
  rfl

theorem aux2358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2358 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2358 (by decide)]
  rfl

theorem aux2359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2359 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2359 (by decide)]
  rfl

theorem aux2360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2360 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2360 (by decide)]
  rfl

theorem aux2361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2361 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2361 (by decide)]
  rfl

theorem aux2362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2362 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2362 (by decide)]
  rfl

theorem aux2363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2363 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2363 (by decide)]
  rfl

theorem aux2364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2364 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2364 (by decide)]
  rfl

theorem aux2365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2365 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2365 (by decide)]
  rfl

theorem aux2366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2366 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 3]) pair_4 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2366 (by decide)]
  rfl

theorem aux2567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2567 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2567 (by decide)]
  rfl

theorem aux2568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2568 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2568 (by decide)]
  rfl

theorem aux2569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2569 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2569 (by decide)]
  rfl

theorem aux2570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2570 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2570 (by decide)]
  rfl

theorem aux2571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2571 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2571 (by decide)]
  rfl

theorem aux2572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2572 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2572 (by decide)]
  rfl

theorem aux2573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2573 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2573 (by decide)]
  rfl

theorem aux2574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2574 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2574 (by decide)]
  rfl

theorem aux2575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2575 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2575 (by decide)]
  rfl

theorem aux2576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2576 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2576 (by decide)]
  rfl

theorem aux2577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2577 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2577 (by decide)]
  rfl

theorem aux2578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2578 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2578 (by decide)]
  rfl

theorem aux2579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2579 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2579 (by decide)]
  rfl

theorem aux2580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2580 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2580 (by decide)]
  rfl

theorem aux2581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2581 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2581 (by decide)]
  rfl

theorem aux2582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2582 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2582 (by decide)]
  rfl

theorem aux2583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2583 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2583 (by decide)]
  rfl

theorem aux2584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2584 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2584 (by decide)]
  rfl

theorem aux2585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2585 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2585 (by decide)]
  rfl

theorem aux2586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2586 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2586 (by decide)]
  rfl

theorem aux2587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2587 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2587 (by decide)]
  rfl

theorem aux2588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2588 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2588 (by decide)]
  rfl

theorem aux2589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2589 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2589 (by decide)]
  rfl

theorem aux2590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2590 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2590 (by decide)]
  rfl

theorem aux2591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2591 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2591 (by decide)]
  rfl

theorem aux2592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2592 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2592 (by decide)]
  rfl

theorem aux2593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2593 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2593 (by decide)]
  rfl

theorem aux2594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2594 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2594 (by decide)]
  rfl

theorem aux2595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2595 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2595 (by decide)]
  rfl

theorem aux2596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2596 (by decide)]
  rfl

theorem aux2597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2597 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2597 (by decide)]
  rfl

theorem aux2598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2598 (by decide)]
  rfl

theorem aux2599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2599 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2599 (by decide)]
  rfl

theorem aux2600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2600 (by decide)]
  rfl

theorem aux2601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2601 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2601 (by decide)]
  rfl

theorem aux2602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2602 (by decide)]
  rfl

theorem aux2603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2603 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2603 (by decide)]
  rfl

theorem aux2604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2604 (by decide)]
  rfl

theorem aux2605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2605 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2605 (by decide)]
  rfl

theorem aux2606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2606 (by decide)]
  rfl

theorem aux2607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2607 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2607 (by decide)]
  rfl

theorem aux2608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2608 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2608 (by decide)]
  rfl

theorem aux2609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2609 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2609 (by decide)]
  rfl

theorem aux2610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2610 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2610 (by decide)]
  rfl

theorem aux2611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2611 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2611 (by decide)]
  rfl

theorem aux2612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2612 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2612 (by decide)]
  rfl

theorem aux2613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2613 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2613 (by decide)]
  rfl

theorem aux2614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2614 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2614 (by decide)]
  rfl

theorem aux2615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2615 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2615 (by decide)]
  rfl

theorem aux2616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2616 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2616 (by decide)]
  rfl

theorem aux2617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2617 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2617 (by decide)]
  rfl

theorem aux2618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2618 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2618 (by decide)]
  rfl

theorem aux2619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2619 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2619 (by decide)]
  rfl

theorem aux2620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2620 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2620 (by decide)]
  rfl

theorem aux2621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2621 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2621 (by decide)]
  rfl

theorem aux2622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2622 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2622 (by decide)]
  rfl

theorem aux2623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2623 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2623 (by decide)]
  rfl

theorem aux2624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2624 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2624 (by decide)]
  rfl

theorem aux2625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2625 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2625 (by decide)]
  rfl

theorem aux2626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2626 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2626 (by decide)]
  rfl

theorem aux2627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2627 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2627 (by decide)]
  rfl

theorem aux2628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2628 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2628 (by decide)]
  rfl

theorem aux2629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2629 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2629 (by decide)]
  rfl

theorem aux2630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2630 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2630 (by decide)]
  rfl

theorem aux2631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2631 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2631 (by decide)]
  rfl

theorem aux2632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2632 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2632 (by decide)]
  rfl

theorem aux2633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2633 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2633 (by decide)]
  rfl

theorem aux2634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2634 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2634 (by decide)]
  rfl

theorem aux2635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2635 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2635 (by decide)]
  rfl

theorem aux2636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2636 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2636 (by decide)]
  rfl

theorem aux2637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2637 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2637 (by decide)]
  rfl

theorem aux2638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2638 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2638 (by decide)]
  rfl

theorem aux2639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2639 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2639 (by decide)]
  rfl

theorem aux2640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2640 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2640 (by decide)]
  rfl

theorem aux2641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2641 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2641 (by decide)]
  rfl

theorem aux2642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2642 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2642 (by decide)]
  rfl

theorem aux2643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2643 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2643 (by decide)]
  rfl

theorem aux2644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2644 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2644 (by decide)]
  rfl

theorem aux2645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2645 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2645 (by decide)]
  rfl

theorem aux2646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2646 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2646 (by decide)]
  rfl

theorem aux2647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2647 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2647 (by decide)]
  rfl

theorem aux2648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2648 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2648 (by decide)]
  rfl

theorem aux2649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2649 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2649 (by decide)]
  rfl

theorem aux2650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2650 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2650 (by decide)]
  rfl

theorem aux2651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2651 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2651 (by decide)]
  rfl

theorem aux2652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2652 (by decide)]
  rfl

theorem aux2653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2653 (by decide)]
  rfl

theorem aux2654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2654 (by decide)]
  rfl

theorem aux2655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2655 (by decide)]
  rfl

theorem aux2656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2656 (by decide)]
  rfl

theorem aux2657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2657 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2657 (by decide)]
  rfl

theorem aux2658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2658 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2658 (by decide)]
  rfl

theorem aux2659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2659 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2659 (by decide)]
  rfl

theorem aux2660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2660 (by decide)]
  rfl

theorem aux2661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2661 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2661 (by decide)]
  rfl

theorem aux2662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2662 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2662 (by decide)]
  rfl

theorem aux2663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2663 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2663 (by decide)]
  rfl

theorem aux2664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2664 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 1, 2, 3, 4]) pair_9 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 2664 (by decide)]
  rfl

theorem aux3121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3121 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3121 (by decide)]
  rfl

theorem aux3123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3123 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3123 (by decide)]
  rfl

theorem aux3125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3125 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3125 (by decide)]
  rfl

theorem aux3127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3127 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3127 (by decide)]
  rfl

theorem aux3129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3129 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3129 (by decide)]
  rfl

theorem aux3131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3131 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3131 (by decide)]
  rfl

theorem aux3133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3133 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3133 (by decide)]
  rfl

theorem aux3135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3135 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3135 (by decide)]
  rfl

theorem aux3137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3137 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3137 (by decide)]
  rfl

theorem aux3139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3139 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3139 (by decide)]
  rfl

theorem aux3141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3141 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3141 (by decide)]
  rfl

theorem aux3143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3143 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3143 (by decide)]
  rfl

theorem aux3145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3145 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3145 (by decide)]
  rfl

theorem aux3147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3147 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3147 (by decide)]
  rfl

theorem aux3149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3149 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3149 (by decide)]
  rfl

theorem aux3151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3151 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3151 (by decide)]
  rfl

theorem aux3153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3153 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3153 (by decide)]
  rfl

theorem aux3155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3155 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3155 (by decide)]
  rfl

theorem aux3157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3157 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3157 (by decide)]
  rfl

theorem aux3159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3159 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3159 (by decide)]
  rfl

theorem aux3161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3161 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3161 (by decide)]
  rfl

theorem aux3163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3163 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3163 (by decide)]
  rfl

theorem aux3165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3165 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3165 (by decide)]
  rfl

theorem aux3167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3167 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3167 (by decide)]
  rfl

theorem aux3169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3169 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3169 (by decide)]
  rfl

theorem aux3171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3171 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3171 (by decide)]
  rfl

theorem aux3173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3173 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3173 (by decide)]
  rfl

theorem aux3175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3175 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3175 (by decide)]
  rfl

theorem aux3177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3177 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3177 (by decide)]
  rfl

theorem aux3179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3179 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3179 (by decide)]
  rfl

theorem aux3181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3181 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3181 (by decide)]
  rfl

theorem aux3183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3183 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3183 (by decide)]
  rfl

theorem aux3185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3185 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3185 (by decide)]
  rfl

theorem aux3187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3187 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3187 (by decide)]
  rfl

theorem aux3189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3189 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3189 (by decide)]
  rfl

theorem aux3191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3191 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3191 (by decide)]
  rfl

theorem aux3193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3193 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3193 (by decide)]
  rfl

theorem aux3195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3195 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3195 (by decide)]
  rfl

theorem aux3197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3197 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3197 (by decide)]
  rfl

theorem aux3199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3199 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3199 (by decide)]
  rfl

theorem aux3201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3201 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3201 (by decide)]
  rfl

theorem aux3203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3203 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3203 (by decide)]
  rfl

theorem aux3205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3205 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3205 (by decide)]
  rfl

theorem aux3207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3207 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3207 (by decide)]
  rfl

theorem aux3209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3209 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3209 (by decide)]
  rfl

theorem aux3211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3211 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3211 (by decide)]
  rfl

theorem aux3213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3213 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3213 (by decide)]
  rfl

theorem aux3215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3215 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3215 (by decide)]
  rfl

theorem aux3217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3217 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_10 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3217 (by decide)]
  rfl

theorem aux3223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3223 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3223 (by decide)]
  rfl

theorem aux3224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3224 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3224 (by decide)]
  rfl

theorem aux3225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3225 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3225 (by decide)]
  rfl

theorem aux3226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3226 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3226 (by decide)]
  rfl

theorem aux3227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3227 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3227 (by decide)]
  rfl

theorem aux3228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3228 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3228 (by decide)]
  rfl

theorem aux3229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3229 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3229 (by decide)]
  rfl

theorem aux3230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3230 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3230 (by decide)]
  rfl

theorem aux3231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3231 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3231 (by decide)]
  rfl

theorem aux3232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3232 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3232 (by decide)]
  rfl

theorem aux3233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3233 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3233 (by decide)]
  rfl

theorem aux3234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3234 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3234 (by decide)]
  rfl

theorem aux3235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3235 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3235 (by decide)]
  rfl

theorem aux3236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3236 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3236 (by decide)]
  rfl

theorem aux3237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3237 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3237 (by decide)]
  rfl

theorem aux3238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3238 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3238 (by decide)]
  rfl

theorem aux3239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3239 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3239 (by decide)]
  rfl

theorem aux3240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3240 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3240 (by decide)]
  rfl

theorem aux3241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3241 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3241 (by decide)]
  rfl

theorem aux3242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3242 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3242 (by decide)]
  rfl

theorem aux3243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3243 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3243 (by decide)]
  rfl

theorem aux3244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3244 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3244 (by decide)]
  rfl

theorem aux3245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3245 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3245 (by decide)]
  rfl

theorem aux3246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3246 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3246 (by decide)]
  rfl

theorem aux3247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3247 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3247 (by decide)]
  rfl

theorem aux3248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3248 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3248 (by decide)]
  rfl

theorem aux3249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3249 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3249 (by decide)]
  rfl

theorem aux3250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3250 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 0, 2]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3250 (by decide)]
  rfl

theorem aux3415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3415 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3415 (by decide)]
  rfl

theorem aux3417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3417 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3417 (by decide)]
  rfl

theorem aux3419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3419 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3419 (by decide)]
  rfl

theorem aux3421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3421 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3421 (by decide)]
  rfl

theorem aux3423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3423 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3423 (by decide)]
  rfl

theorem aux3425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3425 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3425 (by decide)]
  rfl

theorem aux3427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3427 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3427 (by decide)]
  rfl

theorem aux3429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3429 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3429 (by decide)]
  rfl

theorem aux3431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3431 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3431 (by decide)]
  rfl

theorem aux3433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3433 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3433 (by decide)]
  rfl

theorem aux3435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3435 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3435 (by decide)]
  rfl

theorem aux3437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3437 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3437 (by decide)]
  rfl

theorem aux3439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3439 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3439 (by decide)]
  rfl

theorem aux3441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3441 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3441 (by decide)]
  rfl

theorem aux3443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3443 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3443 (by decide)]
  rfl

theorem aux3445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3445 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3445 (by decide)]
  rfl

theorem aux3447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3447 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3447 (by decide)]
  rfl

theorem aux3449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3449 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3449 (by decide)]
  rfl

theorem aux3451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3451 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3451 (by decide)]
  rfl

theorem aux3453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3453 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3453 (by decide)]
  rfl

theorem aux3455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3455 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3455 (by decide)]
  rfl

theorem aux3457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3457 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3457 (by decide)]
  rfl

theorem aux3459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3459 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3459 (by decide)]
  rfl

theorem aux3461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3461 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3461 (by decide)]
  rfl

theorem aux3463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3463 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3463 (by decide)]
  rfl

theorem aux3465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3465 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3465 (by decide)]
  rfl

theorem aux3467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3467 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3467 (by decide)]
  rfl

theorem aux3469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3469 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 0, 3]) pair_11 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3469 (by decide)]
  rfl

theorem aux3813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3813 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3813 (by decide)]
  rfl

theorem aux3814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3814 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3814 (by decide)]
  rfl

theorem aux3815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3815 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3815 (by decide)]
  rfl

theorem aux3816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3816 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3816 (by decide)]
  rfl

theorem aux3817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3817 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3817 (by decide)]
  rfl

theorem aux3818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3818 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3818 (by decide)]
  rfl

theorem aux3819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3819 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3819 (by decide)]
  rfl

theorem aux3820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3820 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3820 (by decide)]
  rfl

theorem aux3821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3821 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3821 (by decide)]
  rfl

theorem aux3822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3822 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3822 (by decide)]
  rfl

theorem aux3823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3823 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3823 (by decide)]
  rfl

theorem aux3824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3824 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3824 (by decide)]
  rfl

theorem aux3825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3825 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3825 (by decide)]
  rfl

theorem aux3826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3826 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3826 (by decide)]
  rfl

theorem aux3827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3827 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3827 (by decide)]
  rfl

theorem aux3828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3828 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3828 (by decide)]
  rfl

theorem aux3829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3829 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3829 (by decide)]
  rfl

theorem aux3830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3830 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3830 (by decide)]
  rfl

theorem aux3831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3831 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3831 (by decide)]
  rfl

theorem aux3832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3832 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3832 (by decide)]
  rfl

theorem aux3833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3833 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3833 (by decide)]
  rfl

theorem aux3834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3834 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3834 (by decide)]
  rfl

theorem aux3835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3835 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3835 (by decide)]
  rfl

theorem aux3836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3836 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3836 (by decide)]
  rfl

theorem aux3837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3837 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3837 (by decide)]
  rfl

theorem aux3838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3838 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3838 (by decide)]
  rfl

theorem aux3839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3839 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3839 (by decide)]
  rfl

theorem aux3840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3840 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3840 (by decide)]
  rfl

theorem aux3841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3841 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3841 (by decide)]
  rfl

theorem aux3842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3842 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3842 (by decide)]
  rfl

theorem aux3843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3843 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3843 (by decide)]
  rfl

theorem aux3844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3844 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3844 (by decide)]
  rfl

theorem aux3845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3845 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3845 (by decide)]
  rfl

theorem aux3846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3846 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3846 (by decide)]
  rfl

theorem aux3847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3847 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3847 (by decide)]
  rfl

theorem aux3848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3848 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3848 (by decide)]
  rfl

theorem aux3849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3849 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3849 (by decide)]
  rfl

theorem aux3850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3850 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3850 (by decide)]
  rfl

theorem aux3851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3851 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3851 (by decide)]
  rfl

theorem aux3852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3852 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3852 (by decide)]
  rfl

theorem aux3853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3853 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3853 (by decide)]
  rfl

theorem aux3854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3854 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3854 (by decide)]
  rfl

theorem aux3855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3855 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3855 (by decide)]
  rfl

theorem aux3856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3856 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3856 (by decide)]
  rfl

theorem aux3857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3857 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3857 (by decide)]
  rfl

theorem aux3858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3858 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3858 (by decide)]
  rfl

theorem aux3859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3859 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3859 (by decide)]
  rfl

theorem aux3860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3860 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3860 (by decide)]
  rfl

theorem aux3861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3861 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3861 (by decide)]
  rfl

theorem aux3862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3862 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3862 (by decide)]
  rfl

theorem aux3863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3863 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3863 (by decide)]
  rfl

theorem aux3864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3864 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3864 (by decide)]
  rfl

theorem aux3865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3865 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3865 (by decide)]
  rfl

theorem aux3866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3866 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3866 (by decide)]
  rfl

theorem aux3867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3867 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3867 (by decide)]
  rfl

theorem aux3868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3868 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 1]) pair_12 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 3868 (by decide)]
  rfl

theorem aux4007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4007 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4007 (by decide)]
  rfl

theorem aux4008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4008 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4008 (by decide)]
  rfl

theorem aux4009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4009 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4009 (by decide)]
  rfl

theorem aux4010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4010 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4010 (by decide)]
  rfl

theorem aux4011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4011 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4011 (by decide)]
  rfl

theorem aux4012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4012 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4012 (by decide)]
  rfl

theorem aux4013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4013 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4013 (by decide)]
  rfl

theorem aux4014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4014 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4014 (by decide)]
  rfl

theorem aux4015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4015 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4015 (by decide)]
  rfl

theorem aux4016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4016 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4016 (by decide)]
  rfl

theorem aux4017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4017 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4017 (by decide)]
  rfl

theorem aux4018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4018 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4018 (by decide)]
  rfl

theorem aux4019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4019 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4019 (by decide)]
  rfl

theorem aux4020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4020 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4020 (by decide)]
  rfl

theorem aux4021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4021 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4021 (by decide)]
  rfl

theorem aux4022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4022 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4022 (by decide)]
  rfl

theorem aux4023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4023 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4023 (by decide)]
  rfl

theorem aux4024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4024 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4024 (by decide)]
  rfl

theorem aux4025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4025 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4025 (by decide)]
  rfl

theorem aux4026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4026 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4026 (by decide)]
  rfl

theorem aux4027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4027 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4027 (by decide)]
  rfl

theorem aux4028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4028 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4028 (by decide)]
  rfl

theorem aux4029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4029 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4029 (by decide)]
  rfl

theorem aux4030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4030 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4030 (by decide)]
  rfl

theorem aux4031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4031 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4031 (by decide)]
  rfl

theorem aux4032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4032 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4032 (by decide)]
  rfl

theorem aux4033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4033 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4033 (by decide)]
  rfl

theorem aux4034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4034 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4034 (by decide)]
  rfl

theorem aux4035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4035 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4035 (by decide)]
  rfl

theorem aux4036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4036 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4036 (by decide)]
  rfl

theorem aux4037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4037 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4037 (by decide)]
  rfl

theorem aux4038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4038 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4038 (by decide)]
  rfl

theorem aux4039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4039 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4039 (by decide)]
  rfl

theorem aux4040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4040 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4040 (by decide)]
  rfl

theorem aux4041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4041 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4041 (by decide)]
  rfl

theorem aux4042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4042 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4042 (by decide)]
  rfl

theorem aux4043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4043 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4043 (by decide)]
  rfl

theorem aux4044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4044 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4044 (by decide)]
  rfl

theorem aux4045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4045 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4045 (by decide)]
  rfl

theorem aux4046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4046 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4046 (by decide)]
  rfl

theorem aux4047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4047 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4047 (by decide)]
  rfl

theorem aux4048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4048 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4048 (by decide)]
  rfl

theorem aux4049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4049 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4049 (by decide)]
  rfl

theorem aux4050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4050 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4050 (by decide)]
  rfl

theorem aux4051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4051 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4051 (by decide)]
  rfl

theorem aux4052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4052 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4052 (by decide)]
  rfl

theorem aux4053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4053 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4053 (by decide)]
  rfl

theorem aux4054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4054 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4054 (by decide)]
  rfl

theorem aux4055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4055 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4055 (by decide)]
  rfl

theorem aux4056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4056 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4056 (by decide)]
  rfl

theorem aux4057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4057 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4057 (by decide)]
  rfl

theorem aux4058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4058 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4058 (by decide)]
  rfl

theorem aux4059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4059 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4059 (by decide)]
  rfl

theorem aux4060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4060 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4060 (by decide)]
  rfl

theorem aux4061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4061 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4061 (by decide)]
  rfl

theorem aux4062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4062 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 2]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4062 (by decide)]
  rfl

theorem aux4183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4183 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4183 (by decide)]
  rfl

theorem aux4184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4184 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4184 (by decide)]
  rfl

theorem aux4185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4185 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4185 (by decide)]
  rfl

theorem aux4186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4186 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4186 (by decide)]
  rfl

theorem aux4187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4187 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4187 (by decide)]
  rfl

theorem aux4188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4188 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4188 (by decide)]
  rfl

theorem aux4189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4189 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4189 (by decide)]
  rfl

theorem aux4190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4190 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4190 (by decide)]
  rfl

theorem aux4191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4191 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4191 (by decide)]
  rfl

theorem aux4192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4192 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4192 (by decide)]
  rfl

theorem aux4193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4193 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4193 (by decide)]
  rfl

theorem aux4194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4194 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4194 (by decide)]
  rfl

theorem aux4195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4195 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4195 (by decide)]
  rfl

theorem aux4196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4196 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4196 (by decide)]
  rfl

theorem aux4197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4197 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4197 (by decide)]
  rfl

theorem aux4198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4198 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4198 (by decide)]
  rfl

theorem aux4199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4199 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4199 (by decide)]
  rfl

theorem aux4200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4200 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4200 (by decide)]
  rfl

theorem aux4201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4201 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4201 (by decide)]
  rfl

theorem aux4202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4202 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4202 (by decide)]
  rfl

theorem aux4203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4203 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4203 (by decide)]
  rfl

theorem aux4204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4204 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4204 (by decide)]
  rfl

theorem aux4205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4205 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4205 (by decide)]
  rfl

theorem aux4206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4206 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4206 (by decide)]
  rfl

theorem aux4207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4207 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4207 (by decide)]
  rfl

theorem aux4208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4208 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4208 (by decide)]
  rfl

theorem aux4209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4209 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4209 (by decide)]
  rfl

theorem aux4210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4210 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4210 (by decide)]
  rfl

theorem aux4211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4211 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4211 (by decide)]
  rfl

theorem aux4212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4212 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4212 (by decide)]
  rfl

theorem aux4213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4213 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4213 (by decide)]
  rfl

theorem aux4214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4214 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4214 (by decide)]
  rfl

theorem aux4215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4215 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4215 (by decide)]
  rfl

theorem aux4216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4216 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4216 (by decide)]
  rfl

theorem aux4217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4217 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4217 (by decide)]
  rfl

theorem aux4218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4218 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4218 (by decide)]
  rfl

theorem aux4219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4219 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4219 (by decide)]
  rfl

theorem aux4220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4220 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4220 (by decide)]
  rfl

theorem aux4221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4221 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4221 (by decide)]
  rfl

theorem aux4222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4222 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4222 (by decide)]
  rfl

theorem aux4223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4223 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4223 (by decide)]
  rfl

theorem aux4224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4224 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4224 (by decide)]
  rfl

theorem aux4225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4225 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4225 (by decide)]
  rfl

theorem aux4226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4226 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4226 (by decide)]
  rfl

theorem aux4227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4227 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4227 (by decide)]
  rfl

theorem aux4228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4228 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4228 (by decide)]
  rfl

theorem aux4229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4229 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4229 (by decide)]
  rfl

theorem aux4230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4230 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4230 (by decide)]
  rfl

theorem aux4231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4231 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4231 (by decide)]
  rfl

theorem aux4232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4232 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4232 (by decide)]
  rfl

theorem aux4233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4233 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4233 (by decide)]
  rfl

theorem aux4234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4234 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4234 (by decide)]
  rfl

theorem aux4235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4235 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4235 (by decide)]
  rfl

theorem aux4236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4236 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4236 (by decide)]
  rfl

theorem aux4237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4237 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4237 (by decide)]
  rfl

theorem aux4238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4238 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4238 (by decide)]
  rfl

theorem aux4249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4249 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4249 (by decide)]
  rfl

theorem aux4250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4250 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4250 (by decide)]
  rfl

theorem aux4251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4251 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4251 (by decide)]
  rfl

theorem aux4252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4252 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4252 (by decide)]
  rfl

theorem aux4253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4253 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4253 (by decide)]
  rfl

theorem aux4254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4254 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4254 (by decide)]
  rfl

theorem aux4255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4255 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4255 (by decide)]
  rfl

theorem aux4256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4256 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4256 (by decide)]
  rfl

theorem aux4257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4257 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4257 (by decide)]
  rfl

theorem aux4258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4258 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4258 (by decide)]
  rfl

theorem aux4259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4259 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4259 (by decide)]
  rfl

theorem aux4260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4260 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4260 (by decide)]
  rfl

theorem aux4261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4261 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4261 (by decide)]
  rfl

theorem aux4262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4262 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4262 (by decide)]
  rfl

theorem aux4263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4263 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4263 (by decide)]
  rfl

theorem aux4264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4264 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4264 (by decide)]
  rfl

theorem aux4265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4265 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4265 (by decide)]
  rfl

theorem aux4266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4266 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4266 (by decide)]
  rfl

theorem aux4267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4267 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4267 (by decide)]
  rfl

theorem aux4268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4268 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4268 (by decide)]
  rfl

theorem aux4269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4269 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4269 (by decide)]
  rfl

theorem aux4270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4270 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4270 (by decide)]
  rfl

theorem aux4271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4271 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4271 (by decide)]
  rfl

theorem aux4272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4272 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4272 (by decide)]
  rfl

theorem aux4273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4273 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4273 (by decide)]
  rfl

theorem aux4274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4274 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4274 (by decide)]
  rfl

theorem aux4275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4275 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4275 (by decide)]
  rfl

theorem aux4276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4276 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4276 (by decide)]
  rfl

theorem aux4277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4277 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4277 (by decide)]
  rfl

theorem aux4278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4278 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4278 (by decide)]
  rfl

theorem aux4279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4279 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4279 (by decide)]
  rfl

theorem aux4280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4280 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4280 (by decide)]
  rfl

theorem aux4281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4281 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4281 (by decide)]
  rfl

theorem aux4282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4282 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4282 (by decide)]
  rfl

theorem aux4283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4283 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4283 (by decide)]
  rfl

theorem aux4284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4284 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4284 (by decide)]
  rfl

theorem aux4285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4285 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4285 (by decide)]
  rfl

theorem aux4286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4286 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4286 (by decide)]
  rfl

theorem aux4287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4287 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4287 (by decide)]
  rfl

theorem aux4288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4288 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4288 (by decide)]
  rfl

theorem aux4289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4289 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4289 (by decide)]
  rfl

theorem aux4290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4290 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4290 (by decide)]
  rfl

theorem aux4291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4291 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4291 (by decide)]
  rfl

theorem aux4292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4292 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4292 (by decide)]
  rfl

theorem aux4293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4293 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4293 (by decide)]
  rfl

theorem aux4294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4294 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4294 (by decide)]
  rfl

theorem aux4295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4295 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4295 (by decide)]
  rfl

theorem aux4296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4296 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 3, 3]) pair_13 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4296 (by decide)]
  rfl

theorem aux4904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4904 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4904 (by decide)]
  rfl

theorem aux4906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4906 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4906 (by decide)]
  rfl

theorem aux4908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4908 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4908 (by decide)]
  rfl

theorem aux4910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4910 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4910 (by decide)]
  rfl

theorem aux4912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4912 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4912 (by decide)]
  rfl

theorem aux4914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4914 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4914 (by decide)]
  rfl

theorem aux4916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4916 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4916 (by decide)]
  rfl

theorem aux4918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4918 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4918 (by decide)]
  rfl

theorem aux4920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4920 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4920 (by decide)]
  rfl

theorem aux4922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4922 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4922 (by decide)]
  rfl

theorem aux4924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4924 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4924 (by decide)]
  rfl

theorem aux4926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4926 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4926 (by decide)]
  rfl

theorem aux4928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4928 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4928 (by decide)]
  rfl

theorem aux4930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4930 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4930 (by decide)]
  rfl

theorem aux4932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4932 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4932 (by decide)]
  rfl

theorem aux4934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4934 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4934 (by decide)]
  rfl

theorem aux4936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4936 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4936 (by decide)]
  rfl

theorem aux4938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4938 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t A (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4938 (by decide)]
  rfl

theorem aux4940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4940 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4940 (by decide)]
  rfl

theorem aux4942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4942 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4942 (by decide)]
  rfl

theorem aux4944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4944 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4944 (by decide)]
  rfl

theorem aux4946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4946 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4946 (by decide)]
  rfl

theorem aux4948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4948 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4948 (by decide)]
  rfl

theorem aux4950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4950 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4950 (by decide)]
  rfl

theorem aux4952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4952 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4952 (by decide)]
  rfl

theorem aux4954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4954 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4954 (by decide)]
  rfl

theorem aux4956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4956 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4956 (by decide)]
  rfl

theorem aux4958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4958 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 2]) pair_14 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 4958 (by decide)]
  rfl

theorem aux5503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5503 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5503 (by decide)]
  rfl

theorem aux5504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5504 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5504 (by decide)]
  rfl

theorem aux5505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5505 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5505 (by decide)]
  rfl

theorem aux5506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5506 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5506 (by decide)]
  rfl

theorem aux5507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5507 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5507 (by decide)]
  rfl

theorem aux5508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5508 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5508 (by decide)]
  rfl

theorem aux5509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5509 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5509 (by decide)]
  rfl

theorem aux5510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5510 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5510 (by decide)]
  rfl

theorem aux5511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5511 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5511 (by decide)]
  rfl

theorem aux5512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5512 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5512 (by decide)]
  rfl

theorem aux5513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5513 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5513 (by decide)]
  rfl

theorem aux5514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5514 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5514 (by decide)]
  rfl

theorem aux5515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5515 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5515 (by decide)]
  rfl

theorem aux5516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5516 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5516 (by decide)]
  rfl

theorem aux5517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5517 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5517 (by decide)]
  rfl

theorem aux5518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5518 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5518 (by decide)]
  rfl

theorem aux5519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5519 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5519 (by decide)]
  rfl

theorem aux5520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5520 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5520 (by decide)]
  rfl

theorem aux5521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5521 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5521 (by decide)]
  rfl

theorem aux5522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5522 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5522 (by decide)]
  rfl

theorem aux5523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5523 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5523 (by decide)]
  rfl

theorem aux5524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5524 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5524 (by decide)]
  rfl

theorem aux5525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5525 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5525 (by decide)]
  rfl

theorem aux5526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5526 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5526 (by decide)]
  rfl

theorem aux5527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5527 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5527 (by decide)]
  rfl

theorem aux5528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5528 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5528 (by decide)]
  rfl

theorem aux5529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5529 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5529 (by decide)]
  rfl

theorem aux5530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5530 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5530 (by decide)]
  rfl

theorem aux5531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5531 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5531 (by decide)]
  rfl

theorem aux5532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5532 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5532 (by decide)]
  rfl

theorem aux5533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5533 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5533 (by decide)]
  rfl

theorem aux5534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5534 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5534 (by decide)]
  rfl

theorem aux5535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5535 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5535 (by decide)]
  rfl

theorem aux5536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5536 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5536 (by decide)]
  rfl

theorem aux5537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5537 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5537 (by decide)]
  rfl

theorem aux5538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5538 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5538 (by decide)]
  rfl

theorem aux5539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5539 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5539 (by decide)]
  rfl

theorem aux5540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5540 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5540 (by decide)]
  rfl

theorem aux5541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5541 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5541 (by decide)]
  rfl

theorem aux5542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5542 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5542 (by decide)]
  rfl

theorem aux5543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5543 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5543 (by decide)]
  rfl

theorem aux5544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5544 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5544 (by decide)]
  rfl

theorem aux5545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5545 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5545 (by decide)]
  rfl

theorem aux5546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5546 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5546 (by decide)]
  rfl

theorem aux5547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5547 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5547 (by decide)]
  rfl

theorem aux5548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5548 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5548 (by decide)]
  rfl

theorem aux5549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5549 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5549 (by decide)]
  rfl

theorem aux5550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5550 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5550 (by decide)]
  rfl

theorem aux5551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5551 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5551 (by decide)]
  rfl

theorem aux5552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5552 (by decide)]
  rfl

theorem aux5553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5553 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5553 (by decide)]
  rfl

theorem aux5554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5554 (by decide)]
  rfl

theorem aux5555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5555 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5555 (by decide)]
  rfl

theorem aux5556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5556 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5556 (by decide)]
  rfl

theorem aux5557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5557 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5557 (by decide)]
  rfl

theorem aux5558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5558 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 2, 3, 4, 4]) pair_14 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 5558 (by decide)]
  rfl

theorem aux8265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8265 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8265 (by decide)]
  rfl

theorem aux8266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8266 (by decide)]
  rfl

theorem aux8267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8267 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8267 (by decide)]
  rfl

theorem aux8268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8268 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8268 (by decide)]
  rfl

theorem aux8269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8269 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8269 (by decide)]
  rfl

theorem aux8270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8270 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8270 (by decide)]
  rfl

theorem aux8271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8271 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8271 (by decide)]
  rfl

theorem aux8272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8272 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8272 (by decide)]
  rfl

theorem aux8273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8273 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8273 (by decide)]
  rfl

theorem aux8274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8274 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8274 (by decide)]
  rfl

theorem aux8275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8275 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8275 (by decide)]
  rfl

theorem aux8276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8276 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8276 (by decide)]
  rfl

theorem aux8277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8277 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8277 (by decide)]
  rfl

theorem aux8278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8278 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8278 (by decide)]
  rfl

theorem aux8279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8279 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8279 (by decide)]
  rfl

theorem aux8280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8280 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8280 (by decide)]
  rfl

theorem aux8281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8281 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8281 (by decide)]
  rfl

theorem aux8282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8282 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8282 (by decide)]
  rfl

theorem aux8283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8283 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8283 (by decide)]
  rfl

theorem aux8284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8284 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8284 (by decide)]
  rfl

theorem aux8285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8285 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8285 (by decide)]
  rfl

theorem aux8286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8286 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8286 (by decide)]
  rfl

theorem aux8287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8287 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8287 (by decide)]
  rfl

theorem aux8288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8288 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8288 (by decide)]
  rfl

theorem aux8289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8289 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8289 (by decide)]
  rfl

theorem aux8290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8290 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8290 (by decide)]
  rfl

theorem aux8291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8291 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8291 (by decide)]
  rfl

theorem aux8292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8292 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8292 (by decide)]
  rfl

theorem aux8293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8293 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8293 (by decide)]
  rfl

theorem aux8294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8294 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8294 (by decide)]
  rfl

theorem aux8295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8295 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8295 (by decide)]
  rfl

theorem aux8296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8296 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8296 (by decide)]
  rfl

theorem aux8297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8297 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8297 (by decide)]
  rfl

theorem aux8298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8298 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8298 (by decide)]
  rfl

theorem aux8299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8299 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8299 (by decide)]
  rfl

theorem aux8300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8300 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8300 (by decide)]
  rfl

theorem aux8301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8301 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8301 (by decide)]
  rfl

theorem aux8302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8302 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8302 (by decide)]
  rfl

theorem aux8303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8303 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8303 (by decide)]
  rfl

theorem aux8304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8304 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8304 (by decide)]
  rfl

theorem aux8305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8305 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8305 (by decide)]
  rfl

theorem aux8306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8306 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8306 (by decide)]
  rfl

theorem aux8307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8307 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8307 (by decide)]
  rfl

theorem aux8308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8308 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8308 (by decide)]
  rfl

theorem aux8309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8309 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8309 (by decide)]
  rfl

theorem aux8310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8310 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8310 (by decide)]
  rfl

theorem aux8311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8311 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8311 (by decide)]
  rfl

theorem aux8312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8312 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8312 (by decide)]
  rfl

theorem aux8313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8313 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8313 (by decide)]
  rfl

theorem aux8314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8314 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8314 (by decide)]
  rfl

theorem aux8315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8315 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8315 (by decide)]
  rfl

theorem aux8316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8316 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8316 (by decide)]
  rfl

theorem aux8317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8317 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8317 (by decide)]
  rfl

theorem aux8318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8318 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8318 (by decide)]
  rfl

theorem aux8319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8319 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8319 (by decide)]
  rfl

theorem aux8320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8320 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 0, 3]) pair_15 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8320 (by decide)]
  rfl

theorem aux8813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8813 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8813 (by decide)]
  rfl

theorem aux8815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8815 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8815 (by decide)]
  rfl

theorem aux8817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8817 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8817 (by decide)]
  rfl

theorem aux8819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8819 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8819 (by decide)]
  rfl

theorem aux8821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8821 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8821 (by decide)]
  rfl

theorem aux8823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8823 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8823 (by decide)]
  rfl

theorem aux8825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8825 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8825 (by decide)]
  rfl

theorem aux8827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8827 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8827 (by decide)]
  rfl

theorem aux8829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8829 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8829 (by decide)]
  rfl

theorem aux8831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8831 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8831 (by decide)]
  rfl

theorem aux8833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8833 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8833 (by decide)]
  rfl

theorem aux8835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8835 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8835 (by decide)]
  rfl

theorem aux8837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8837 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8837 (by decide)]
  rfl

theorem aux8839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8839 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8839 (by decide)]
  rfl

theorem aux8841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8841 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8841 (by decide)]
  rfl

theorem aux8843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8843 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8843 (by decide)]
  rfl

theorem aux8845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8845 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8845 (by decide)]
  rfl

theorem aux8847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8847 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8847 (by decide)]
  rfl

theorem aux8849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8849 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8849 (by decide)]
  rfl

theorem aux8851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8851 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8851 (by decide)]
  rfl

theorem aux8853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8853 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8853 (by decide)]
  rfl

theorem aux8855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8855 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8855 (by decide)]
  rfl

theorem aux8857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8857 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8857 (by decide)]
  rfl

theorem aux8859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8859 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8859 (by decide)]
  rfl

theorem aux8861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8861 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8861 (by decide)]
  rfl

theorem aux8863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8863 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8863 (by decide)]
  rfl

theorem aux8865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8865 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8865 (by decide)]
  rfl

theorem aux8867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8867 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8867 (by decide)]
  rfl

theorem aux8869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8869 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8869 (by decide)]
  rfl

theorem aux8871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8871 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8871 (by decide)]
  rfl

theorem aux8873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8873 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8873 (by decide)]
  rfl

theorem aux8875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8875 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8875 (by decide)]
  rfl

theorem aux8877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8877 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8877 (by decide)]
  rfl

theorem aux8879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8879 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8879 (by decide)]
  rfl

theorem aux8881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8881 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8881 (by decide)]
  rfl

theorem aux8883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8883 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8883 (by decide)]
  rfl

theorem aux8885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8885 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8885 (by decide)]
  rfl

theorem aux8887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8887 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8887 (by decide)]
  rfl

theorem aux8889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8889 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8889 (by decide)]
  rfl

theorem aux8891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8891 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8891 (by decide)]
  rfl

theorem aux8893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8893 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8893 (by decide)]
  rfl

theorem aux8895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8895 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8895 (by decide)]
  rfl

theorem aux8897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8897 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8897 (by decide)]
  rfl

theorem aux8899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8899 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8899 (by decide)]
  rfl

theorem aux8901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8901 (by decide)]
  rfl

theorem aux8903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8903 (by decide)]
  rfl

theorem aux8905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8905 (by decide)]
  rfl

theorem aux8907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8907 (by decide)]
  rfl

theorem aux8909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_16 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8909 (by decide)]
  rfl

theorem aux8911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8911 (by decide)]
  rfl

theorem aux8912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8912 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8912 (by decide)]
  rfl

theorem aux8913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8913 (by decide)]
  rfl

theorem aux8914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8914 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8914 (by decide)]
  rfl

theorem aux8915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8915 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8915 (by decide)]
  rfl

theorem aux8916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8916 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8916 (by decide)]
  rfl

theorem aux8917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8917 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8917 (by decide)]
  rfl

theorem aux8918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8918 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8918 (by decide)]
  rfl

theorem aux8919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8919 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8919 (by decide)]
  rfl

theorem aux8920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8920 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8920 (by decide)]
  rfl

theorem aux8921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8921 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8921 (by decide)]
  rfl

theorem aux8922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8922 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8922 (by decide)]
  rfl

theorem aux8923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8923 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8923 (by decide)]
  rfl

theorem aux8924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8924 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8924 (by decide)]
  rfl

theorem aux8925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8925 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8925 (by decide)]
  rfl

theorem aux8926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8926 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8926 (by decide)]
  rfl

theorem aux8927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8927 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8927 (by decide)]
  rfl

theorem aux8928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8928 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8928 (by decide)]
  rfl

theorem aux8929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8929 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8929 (by decide)]
  rfl

theorem aux8930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8930 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8930 (by decide)]
  rfl

theorem aux8931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8931 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8931 (by decide)]
  rfl

theorem aux8932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8932 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8932 (by decide)]
  rfl

theorem aux8933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8933 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8933 (by decide)]
  rfl

theorem aux8934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8934 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8934 (by decide)]
  rfl

theorem aux8935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8935 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8935 (by decide)]
  rfl

theorem aux8936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8936 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8936 (by decide)]
  rfl

theorem aux8937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8937 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8937 (by decide)]
  rfl

theorem aux8938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8938 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 2]) pair_8 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 8938 (by decide)]
  rfl

theorem aux9049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9049 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9049 (by decide)]
  rfl

theorem aux9050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9050 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9050 (by decide)]
  rfl

theorem aux9051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9051 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9051 (by decide)]
  rfl

theorem aux9052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9052 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9052 (by decide)]
  rfl

theorem aux9053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9053 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9053 (by decide)]
  rfl

theorem aux9054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9054 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9054 (by decide)]
  rfl

theorem aux9055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9055 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9055 (by decide)]
  rfl

theorem aux9056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9056 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9056 (by decide)]
  rfl

theorem aux9057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9057 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9057 (by decide)]
  rfl

theorem aux9058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9058 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9058 (by decide)]
  rfl

theorem aux9059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9059 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9059 (by decide)]
  rfl

theorem aux9060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9060 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9060 (by decide)]
  rfl

theorem aux9061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9061 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9061 (by decide)]
  rfl

theorem aux9062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9062 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9062 (by decide)]
  rfl

theorem aux9063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9063 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9063 (by decide)]
  rfl

theorem aux9064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9064 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9064 (by decide)]
  rfl

theorem aux9065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9065 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9065 (by decide)]
  rfl

theorem aux9066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9066 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9066 (by decide)]
  rfl

theorem aux9067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9067 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9067 (by decide)]
  rfl

theorem aux9068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9068 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9068 (by decide)]
  rfl

theorem aux9069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9069 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9069 (by decide)]
  rfl

theorem aux9070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9070 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9070 (by decide)]
  rfl

theorem aux9071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9071 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9071 (by decide)]
  rfl

theorem aux9072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9072 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9072 (by decide)]
  rfl

theorem aux9073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9073 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9073 (by decide)]
  rfl

theorem aux9074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9074 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9074 (by decide)]
  rfl

theorem aux9075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9075 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9075 (by decide)]
  rfl

theorem aux9076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9076 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9076 (by decide)]
  rfl

theorem aux9077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9077 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9077 (by decide)]
  rfl

theorem aux9078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9078 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9078 (by decide)]
  rfl

theorem aux9079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9079 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9079 (by decide)]
  rfl

theorem aux9080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9080 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9080 (by decide)]
  rfl

theorem aux9081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9081 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9081 (by decide)]
  rfl

theorem aux9082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9082 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9082 (by decide)]
  rfl

theorem aux9083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9083 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9083 (by decide)]
  rfl

theorem aux9084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9084 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9084 (by decide)]
  rfl

theorem aux9085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9085 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9085 (by decide)]
  rfl

theorem aux9086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9086 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9086 (by decide)]
  rfl

theorem aux9087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9087 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9087 (by decide)]
  rfl

theorem aux9088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9088 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9088 (by decide)]
  rfl

theorem aux9089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9089 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9089 (by decide)]
  rfl

theorem aux9090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9090 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9090 (by decide)]
  rfl

theorem aux9091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9091 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9091 (by decide)]
  rfl

theorem aux9092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9092 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9092 (by decide)]
  rfl

theorem aux9093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9093 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9093 (by decide)]
  rfl

theorem aux9094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9094 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9094 (by decide)]
  rfl

theorem aux9095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9095 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9095 (by decide)]
  rfl

theorem aux9096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9096 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9096 (by decide)]
  rfl

theorem aux9097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9097 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9097 (by decide)]
  rfl

theorem aux9098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9098 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9098 (by decide)]
  rfl

theorem aux9099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9099 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9099 (by decide)]
  rfl

theorem aux9100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9100 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9100 (by decide)]
  rfl

theorem aux9101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9101 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9101 (by decide)]
  rfl

theorem aux9102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9102 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9102 (by decide)]
  rfl

theorem aux9103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9103 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9103 (by decide)]
  rfl

theorem aux9104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9104 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 1, 3]) pair_17 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9104 (by decide)]
  rfl

theorem aux9177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9177 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9177 (by decide)]
  rfl

theorem aux9179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9179 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9179 (by decide)]
  rfl

theorem aux9181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9181 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9181 (by decide)]
  rfl

theorem aux9183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9183 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9183 (by decide)]
  rfl

theorem aux9185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9185 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9185 (by decide)]
  rfl

theorem aux9187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9187 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9187 (by decide)]
  rfl

theorem aux9189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9189 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9189 (by decide)]
  rfl

theorem aux9191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9191 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9191 (by decide)]
  rfl

theorem aux9193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9193 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9193 (by decide)]
  rfl

theorem aux9195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9195 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9195 (by decide)]
  rfl

theorem aux9197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9197 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9197 (by decide)]
  rfl

theorem aux9199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9199 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9199 (by decide)]
  rfl

theorem aux9201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9201 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9201 (by decide)]
  rfl

theorem aux9203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9203 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9203 (by decide)]
  rfl

theorem aux9205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9205 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9205 (by decide)]
  rfl

theorem aux9207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9207 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9207 (by decide)]
  rfl

theorem aux9209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9209 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9209 (by decide)]
  rfl

theorem aux9211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9211 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9211 (by decide)]
  rfl

theorem aux9213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9213 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9213 (by decide)]
  rfl

theorem aux9215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9215 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9215 (by decide)]
  rfl

theorem aux9217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9217 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9217 (by decide)]
  rfl

theorem aux9219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9219 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9219 (by decide)]
  rfl

theorem aux9221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9221 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9221 (by decide)]
  rfl

theorem aux9223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9223 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9223 (by decide)]
  rfl

theorem aux9225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9225 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9225 (by decide)]
  rfl

theorem aux9227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9227 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9227 (by decide)]
  rfl

theorem aux9229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9229 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9229 (by decide)]
  rfl

theorem aux9231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9231 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 1, 4]) pair_18 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9231 (by decide)]
  rfl

theorem aux9577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9577 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9577 (by decide)]
  rfl

theorem aux9579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9579 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9579 (by decide)]
  rfl

theorem aux9581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9581 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9581 (by decide)]
  rfl

theorem aux9583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9583 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9583 (by decide)]
  rfl

theorem aux9585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9585 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9585 (by decide)]
  rfl

theorem aux9587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9587 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9587 (by decide)]
  rfl

theorem aux9589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9589 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9589 (by decide)]
  rfl

theorem aux9591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9591 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9591 (by decide)]
  rfl

theorem aux9593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9593 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9593 (by decide)]
  rfl

theorem aux9595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9595 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9595 (by decide)]
  rfl

theorem aux9597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9597 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9597 (by decide)]
  rfl

theorem aux9599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9599 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9599 (by decide)]
  rfl

theorem aux9601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9601 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9601 (by decide)]
  rfl

theorem aux9603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9603 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9603 (by decide)]
  rfl

theorem aux9605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9605 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9605 (by decide)]
  rfl

theorem aux9607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9607 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9607 (by decide)]
  rfl

theorem aux9609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9609 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9609 (by decide)]
  rfl

theorem aux9611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9611 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9611 (by decide)]
  rfl

theorem aux9613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9613 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9613 (by decide)]
  rfl

theorem aux9615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9615 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9615 (by decide)]
  rfl

theorem aux9617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9617 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9617 (by decide)]
  rfl

theorem aux9619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9619 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9619 (by decide)]
  rfl

theorem aux9621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9621 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9621 (by decide)]
  rfl

theorem aux9623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9623 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9623 (by decide)]
  rfl

theorem aux9625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9625 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9625 (by decide)]
  rfl

theorem aux9627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9627 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9627 (by decide)]
  rfl

theorem aux9629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9629 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9629 (by decide)]
  rfl

theorem aux9631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9631 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 2]) pair_16 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9631 (by decide)]
  rfl

theorem aux9711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9711 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9711 (by decide)]
  rfl

theorem aux9712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9712 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9712 (by decide)]
  rfl

theorem aux9713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9713 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9713 (by decide)]
  rfl

theorem aux9714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9714 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9714 (by decide)]
  rfl

theorem aux9715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9715 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9715 (by decide)]
  rfl

theorem aux9716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9716 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9716 (by decide)]
  rfl

theorem aux9717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9717 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9717 (by decide)]
  rfl

theorem aux9718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9718 (by decide)]
  rfl

theorem aux9719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9719 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9719 (by decide)]
  rfl

theorem aux9720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9720 (by decide)]
  rfl

theorem aux9721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9721 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9721 (by decide)]
  rfl

theorem aux9722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9722 (by decide)]
  rfl

theorem aux9723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9723 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9723 (by decide)]
  rfl

theorem aux9724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9724 (by decide)]
  rfl

theorem aux9725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9725 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9725 (by decide)]
  rfl

theorem aux9726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9726 (by decide)]
  rfl

theorem aux9727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9727 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9727 (by decide)]
  rfl

theorem aux9728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9728 (by decide)]
  rfl

theorem aux9729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9729 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9729 (by decide)]
  rfl

theorem aux9730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9730 (by decide)]
  rfl

theorem aux9731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9731 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9731 (by decide)]
  rfl

theorem aux9732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9732 (by decide)]
  rfl

theorem aux9733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9733 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9733 (by decide)]
  rfl

theorem aux9734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9734 (by decide)]
  rfl

theorem aux9735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9735 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9735 (by decide)]
  rfl

theorem aux9736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9736 (by decide)]
  rfl

theorem aux9737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9737 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9737 (by decide)]
  rfl

theorem aux9738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9738 (by decide)]
  rfl

theorem aux9739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9739 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9739 (by decide)]
  rfl

theorem aux9740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9740 (by decide)]
  rfl

theorem aux9741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9741 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9741 (by decide)]
  rfl

theorem aux9742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9742 (by decide)]
  rfl

theorem aux9743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9743 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9743 (by decide)]
  rfl

theorem aux9744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9744 (by decide)]
  rfl

theorem aux9745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9745 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9745 (by decide)]
  rfl

theorem aux9746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9746 (by decide)]
  rfl

theorem aux9747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9747 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9747 (by decide)]
  rfl

theorem aux9748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9748 (by decide)]
  rfl

theorem aux9749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9749 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9749 (by decide)]
  rfl

theorem aux9750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9750 (by decide)]
  rfl

theorem aux9751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9751 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9751 (by decide)]
  rfl

theorem aux9752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 3, 3]) pair_11 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 9752 (by decide)]
  rfl

theorem aux10718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10718 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10718 (by decide)]
  rfl

theorem aux10720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10720 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10720 (by decide)]
  rfl

theorem aux10722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10722 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10722 (by decide)]
  rfl

theorem aux10724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10724 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10724 (by decide)]
  rfl

theorem aux10726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10726 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10726 (by decide)]
  rfl

theorem aux10728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10728 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10728 (by decide)]
  rfl

theorem aux10730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10730 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10730 (by decide)]
  rfl

theorem aux10732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10732 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10732 (by decide)]
  rfl

theorem aux10734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10734 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10734 (by decide)]
  rfl

theorem aux10736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10736 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10736 (by decide)]
  rfl

theorem aux10738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10738 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10738 (by decide)]
  rfl

theorem aux10740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10740 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10740 (by decide)]
  rfl

theorem aux10742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10742 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10742 (by decide)]
  rfl

theorem aux10744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10744 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10744 (by decide)]
  rfl

theorem aux10746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10746 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10746 (by decide)]
  rfl

theorem aux10748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10748 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10748 (by decide)]
  rfl

theorem aux10750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10750 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10750 (by decide)]
  rfl

theorem aux10752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10752 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10752 (by decide)]
  rfl

theorem aux10754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10754 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10754 (by decide)]
  rfl

theorem aux10756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10756 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10756 (by decide)]
  rfl

theorem aux10758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10758 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10758 (by decide)]
  rfl

theorem aux10760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10760 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10760 (by decide)]
  rfl

theorem aux10762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10762 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10762 (by decide)]
  rfl

theorem aux10764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10764 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10764 (by decide)]
  rfl

theorem aux10766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10766 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10766 (by decide)]
  rfl

theorem aux10768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10768 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10768 (by decide)]
  rfl

theorem aux10770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10770 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10770 (by decide)]
  rfl

theorem aux10772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 10772 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 2, 3, 4, 4]) pair_18 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 10772 (by decide)]
  rfl

theorem aux11169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11169 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11169 (by decide)]
  rfl

theorem aux11170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11170 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11170 (by decide)]
  rfl

theorem aux11171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11171 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11171 (by decide)]
  rfl

theorem aux11172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11172 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11172 (by decide)]
  rfl

theorem aux11173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11173 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11173 (by decide)]
  rfl

theorem aux11174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11174 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11174 (by decide)]
  rfl

theorem aux11175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11175 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11175 (by decide)]
  rfl

theorem aux11176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11176 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11176 (by decide)]
  rfl

theorem aux11177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11177 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11177 (by decide)]
  rfl

theorem aux11178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11178 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11178 (by decide)]
  rfl

theorem aux11179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11179 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11179 (by decide)]
  rfl

theorem aux11180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11180 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11180 (by decide)]
  rfl

theorem aux11181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11181 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11181 (by decide)]
  rfl

theorem aux11182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11182 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11182 (by decide)]
  rfl

theorem aux11183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11183 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11183 (by decide)]
  rfl

theorem aux11184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11184 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11184 (by decide)]
  rfl

theorem aux11185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11185 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11185 (by decide)]
  rfl

theorem aux11186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11186 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11186 (by decide)]
  rfl

theorem aux11187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11187 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11187 (by decide)]
  rfl

theorem aux11188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11188 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11188 (by decide)]
  rfl

theorem aux11189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11189 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11189 (by decide)]
  rfl

theorem aux11190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11190 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11190 (by decide)]
  rfl

theorem aux11191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11191 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11191 (by decide)]
  rfl

theorem aux11192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11192 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11192 (by decide)]
  rfl

theorem aux11193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11193 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11193 (by decide)]
  rfl

theorem aux11194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11194 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11194 (by decide)]
  rfl

theorem aux11195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11195 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11195 (by decide)]
  rfl

theorem aux11196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11196 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11196 (by decide)]
  rfl

theorem aux11197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11197 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11197 (by decide)]
  rfl

theorem aux11198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11198 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11198 (by decide)]
  rfl

theorem aux11199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11199 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11199 (by decide)]
  rfl

theorem aux11200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11200 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11200 (by decide)]
  rfl

theorem aux11201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11201 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11201 (by decide)]
  rfl

theorem aux11202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11202 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11202 (by decide)]
  rfl

theorem aux11203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11203 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11203 (by decide)]
  rfl

theorem aux11204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11204 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11204 (by decide)]
  rfl

theorem aux11205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11205 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11205 (by decide)]
  rfl

theorem aux11206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11206 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11206 (by decide)]
  rfl

theorem aux11207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11207 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11207 (by decide)]
  rfl

theorem aux11208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11208 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11208 (by decide)]
  rfl

theorem aux11209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11209 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11209 (by decide)]
  rfl

theorem aux11210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11210 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11210 (by decide)]
  rfl

theorem aux11211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11211 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11211 (by decide)]
  rfl

theorem aux11212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11212 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11212 (by decide)]
  rfl

theorem aux11213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11213 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11213 (by decide)]
  rfl

theorem aux11214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11214 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11214 (by decide)]
  rfl

theorem aux11215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11215 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11215 (by decide)]
  rfl

theorem aux11216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11216 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11216 (by decide)]
  rfl

theorem aux11217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11217 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11217 (by decide)]
  rfl

theorem aux11218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11218 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11218 (by decide)]
  rfl

theorem aux11219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11219 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11219 (by decide)]
  rfl

theorem aux11220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11220 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11220 (by decide)]
  rfl

theorem aux11221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11221 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11221 (by decide)]
  rfl

theorem aux11222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11222 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11222 (by decide)]
  rfl

theorem aux11223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11223 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11223 (by decide)]
  rfl

theorem aux11224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11224 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11224 (by decide)]
  rfl

theorem aux11225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11225 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11225 (by decide)]
  rfl

theorem aux11226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11226 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11226 (by decide)]
  rfl

theorem aux11227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11227 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11227 (by decide)]
  rfl

theorem aux11228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11228 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11228 (by decide)]
  rfl

theorem aux11229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11229 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11229 (by decide)]
  rfl

theorem aux11230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11230 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11230 (by decide)]
  rfl

theorem aux11231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11231 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11231 (by decide)]
  rfl

theorem aux11232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11232 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11232 (by decide)]
  rfl

theorem aux11233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11233 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11233 (by decide)]
  rfl

theorem aux11234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11234 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11234 (by decide)]
  rfl

theorem aux11235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11235 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11235 (by decide)]
  rfl

theorem aux11236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11236 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11236 (by decide)]
  rfl

theorem aux11237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11237 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11237 (by decide)]
  rfl

theorem aux11238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11238 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11238 (by decide)]
  rfl

theorem aux11239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11239 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11239 (by decide)]
  rfl

theorem aux11240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11240 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11240 (by decide)]
  rfl

theorem aux11241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11241 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11241 (by decide)]
  rfl

theorem aux11242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11242 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11242 (by decide)]
  rfl

theorem aux11243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11243 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11243 (by decide)]
  rfl

theorem aux11244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11244 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11244 (by decide)]
  rfl

theorem aux11245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11245 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11245 (by decide)]
  rfl

theorem aux11246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11246 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11246 (by decide)]
  rfl

theorem aux11247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11247 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11247 (by decide)]
  rfl

theorem aux11248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11248 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11248 (by decide)]
  rfl

theorem aux11249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11249 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11249 (by decide)]
  rfl

theorem aux11250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11250 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11250 (by decide)]
  rfl

theorem aux11251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11251 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11251 (by decide)]
  rfl

theorem aux11252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11252 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11252 (by decide)]
  rfl

theorem aux11253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11253 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11253 (by decide)]
  rfl

theorem aux11254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11254 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11254 (by decide)]
  rfl

theorem aux11255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11255 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11255 (by decide)]
  rfl

theorem aux11256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11256 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11256 (by decide)]
  rfl

theorem aux11257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11257 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11257 (by decide)]
  rfl

theorem aux11258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11258 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11258 (by decide)]
  rfl

theorem aux11259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11259 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11259 (by decide)]
  rfl

theorem aux11260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11260 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11260 (by decide)]
  rfl

theorem aux11261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11261 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11261 (by decide)]
  rfl

theorem aux11262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11262 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11262 (by decide)]
  rfl

theorem aux11263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11263 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11263 (by decide)]
  rfl

theorem aux11264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11264 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11264 (by decide)]
  rfl

theorem aux11265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11265 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11265 (by decide)]
  rfl

theorem aux11266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11266 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 0, 2]) pair_19 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 11266 (by decide)]
  rfl

theorem aux12601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12601 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12601 (by decide)]
  rfl

theorem aux12602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12602 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12602 (by decide)]
  rfl

theorem aux12603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12603 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12603 (by decide)]
  rfl

theorem aux12604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12604 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12604 (by decide)]
  rfl

theorem aux12605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12605 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12605 (by decide)]
  rfl

theorem aux12606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12606 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12606 (by decide)]
  rfl

theorem aux12607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12607 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12607 (by decide)]
  rfl

theorem aux12608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12608 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12608 (by decide)]
  rfl

theorem aux12609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12609 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12609 (by decide)]
  rfl

theorem aux12610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12610 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12610 (by decide)]
  rfl

theorem aux12611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12611 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12611 (by decide)]
  rfl

theorem aux12612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12612 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12612 (by decide)]
  rfl

theorem aux12613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12613 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12613 (by decide)]
  rfl

theorem aux12614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12614 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12614 (by decide)]
  rfl

theorem aux12615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12615 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12615 (by decide)]
  rfl

theorem aux12616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12616 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12616 (by decide)]
  rfl

theorem aux12617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12617 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12617 (by decide)]
  rfl

theorem aux12618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12618 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 396288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 396288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12618 (by decide)]
  rfl

theorem aux12619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12619 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12619 (by decide)]
  rfl

theorem aux12620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12620 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265248) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265248) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12620 (by decide)]
  rfl

theorem aux12621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12621 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12621 (by decide)]
  rfl

theorem aux12622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12622 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 265216) ∧ Paired.Projects G t A (PairedIndex.edgeSet 265216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12622 (by decide)]
  rfl

theorem aux12623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12623 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12623 (by decide)]
  rfl

theorem aux12624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12624 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12624 (by decide)]
  rfl

theorem aux12625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12625 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12625 (by decide)]
  rfl

theorem aux12626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12626 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 134144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 134144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12626 (by decide)]
  rfl

theorem aux12627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12627 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12627 (by decide)]
  rfl

theorem aux12628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12628 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12628 (by decide)]
  rfl

theorem aux12629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12629 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12629 (by decide)]
  rfl

theorem aux12630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12630 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12630 (by decide)]
  rfl

theorem aux12631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12631 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12631 (by decide)]
  rfl

theorem aux12632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12632 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395265) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395265) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12632 (by decide)]
  rfl

theorem aux12633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12633 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12633 (by decide)]
  rfl

theorem aux12634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12634 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264225) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264225) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12634 (by decide)]
  rfl

theorem aux12635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12635 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12635 (by decide)]
  rfl

theorem aux12636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12636 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264193) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12636 (by decide)]
  rfl

theorem aux12637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12637 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12637 (by decide)]
  rfl

theorem aux12638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12638 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133153) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133153) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12638 (by decide)]
  rfl

theorem aux12639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12639 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12639 (by decide)]
  rfl

theorem aux12640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12640 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133121) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133121) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12640 (by decide)]
  rfl

theorem aux12641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12641 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12641 (by decide)]
  rfl

theorem aux12642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12642 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12642 (by decide)]
  rfl

theorem aux12643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12643 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12643 (by decide)]
  rfl

theorem aux12644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12644 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12644 (by decide)]
  rfl

theorem aux12645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12645 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12645 (by decide)]
  rfl

theorem aux12646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12646 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 395264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 395264) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12646 (by decide)]
  rfl

theorem aux12647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12647 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12647 (by decide)]
  rfl

theorem aux12648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12648 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264224) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264224) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12648 (by decide)]
  rfl

theorem aux12649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12649 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12649 (by decide)]
  rfl

theorem aux12650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12650 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 264192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 264192) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12650 (by decide)]
  rfl

theorem aux12651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12651 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12651 (by decide)]
  rfl

theorem aux12652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12652 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133152) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133152) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12652 (by decide)]
  rfl

theorem aux12653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12653 (by decide)]
  rfl

theorem aux12654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12654 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12654 (by decide)]
  rfl

theorem aux12655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12655 (by decide)]
  rfl

theorem aux12656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12656 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12656 (by decide)]
  rfl

theorem aux12657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12657 (by decide)]
  rfl

theorem aux12658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12658 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12658 (by decide)]
  rfl

theorem aux12659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12659 (by decide)]
  rfl

theorem aux12660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394241) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394241) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12660 (by decide)]
  rfl

theorem aux12661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12661 (by decide)]
  rfl

theorem aux12662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263201) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263201) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12662 (by decide)]
  rfl

theorem aux12663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12663 (by decide)]
  rfl

theorem aux12664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263169) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12664 (by decide)]
  rfl

theorem aux12665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12665 (by decide)]
  rfl

theorem aux12666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132129) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12666 (by decide)]
  rfl

theorem aux12667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12667 (by decide)]
  rfl

theorem aux12668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12668 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132097) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12668 (by decide)]
  rfl

theorem aux12669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12669 (by decide)]
  rfl

theorem aux12670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12670 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12670 (by decide)]
  rfl

theorem aux12671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12671 (by decide)]
  rfl

theorem aux12672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12672 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12672 (by decide)]
  rfl

theorem aux12673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12673 (by decide)]
  rfl

theorem aux12674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12674 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 394240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 394240) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12674 (by decide)]
  rfl

theorem aux12675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12675 (by decide)]
  rfl

theorem aux12676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12676 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263200) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263200) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12676 (by decide)]
  rfl

theorem aux12677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12677 (by decide)]
  rfl

theorem aux12678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12678 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 263168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 263168) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12678 (by decide)]
  rfl

theorem aux12679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12679 (by decide)]
  rfl

theorem aux12680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12680 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132128) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12680 (by decide)]
  rfl

theorem aux12681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12681 (by decide)]
  rfl

theorem aux12682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12682 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 132096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 132096) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12682 (by decide)]
  rfl

theorem aux12683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12683 (by decide)]
  rfl

theorem aux12684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12684 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12684 (by decide)]
  rfl

theorem aux12685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12685 (by decide)]
  rfl

theorem aux12686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12686 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12686 (by decide)]
  rfl

theorem aux12687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12687 (by decide)]
  rfl

theorem aux12688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12688 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t A (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12688 (by decide)]
  rfl

theorem aux12689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12689 (by decide)]
  rfl

theorem aux12690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12690 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12690 (by decide)]
  rfl

theorem aux12691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12691 (by decide)]
  rfl

theorem aux12692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12692 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12692 (by decide)]
  rfl

theorem aux12693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12693 (by decide)]
  rfl

theorem aux12694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12694 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12694 (by decide)]
  rfl

theorem aux12695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12695 (by decide)]
  rfl

theorem aux12696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12696 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12696 (by decide)]
  rfl

theorem aux12697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12697 (by decide)]
  rfl

theorem aux12698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12698 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 3]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12698 (by decide)]
  rfl

theorem aux12986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12986 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12986 (by decide)]
  rfl

theorem aux12988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12988 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t A (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12988 (by decide)]
  rfl

theorem aux12990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12990 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 3072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12990 (by decide)]
  rfl

theorem aux12992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12992 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 3104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12992 (by decide)]
  rfl

theorem aux12994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12994 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2049) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2049) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12994 (by decide)]
  rfl

theorem aux12996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12996 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2081) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12996 (by decide)]
  rfl

theorem aux12998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12998 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 12998 (by decide)]
  rfl

theorem aux13000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13000 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 2080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2080) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13000 (by decide)]
  rfl

theorem aux13002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13002 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1025) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1025) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13002 (by decide)]
  rfl

theorem aux13004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13004 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1057) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1057) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13004 (by decide)]
  rfl

theorem aux13006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13006 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1024) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1024) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13006 (by decide)]
  rfl

theorem aux13008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13008 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1056) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13008 (by decide)]
  rfl

theorem aux13010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13010 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13010 (by decide)]
  rfl

theorem aux13012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13012 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t A (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13012 (by decide)]
  rfl

theorem aux13014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13014 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13014 (by decide)]
  rfl

theorem aux13016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13016 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13016 (by decide)]
  rfl

theorem aux13018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13018 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 527360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527360) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13018 (by decide)]
  rfl

theorem aux13020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13020 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 527392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 527392) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13020 (by decide)]
  rfl

theorem aux13022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13022 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526337) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13022 (by decide)]
  rfl

theorem aux13024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13024 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526369) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526369) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13024 (by decide)]
  rfl

theorem aux13026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13026 (by decide)]
  rfl

theorem aux13028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 526368) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526368) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13028 (by decide)]
  rfl

theorem aux13030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525313) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525313) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13030 (by decide)]
  rfl

theorem aux13032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525345) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525345) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13032 (by decide)]
  rfl

theorem aux13034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13034 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525312) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13034 (by decide)]
  rfl

theorem aux13036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13036 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 525344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 525344) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13036 (by decide)]
  rfl

theorem aux13038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13038 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13038 (by decide)]
  rfl

theorem aux13040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13040 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 3, 4, 1, 4]) pair_20 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13040 (by decide)]
  rfl

theorem aux13653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13653 (by decide)]
  rfl

theorem aux13655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 393216) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393216) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13655 (by decide)]
  rfl

theorem aux13657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262176) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13657 (by decide)]
  rfl

theorem aux13659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13659 (by decide)]
  rfl

theorem aux13661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131104) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13661 (by decide)]
  rfl

theorem aux13663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13663 (by decide)]
  rfl

theorem aux13665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13665 (by decide)]
  rfl

theorem aux13667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13667 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13667 (by decide)]
  rfl

theorem aux13669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13669 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 393217) ∧ Paired.Projects G t B (PairedIndex.edgeSet 393217) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13669 (by decide)]
  rfl

theorem aux13671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13671 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262177) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13671 (by decide)]
  rfl

theorem aux13673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13673 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13673 (by decide)]
  rfl

theorem aux13675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13675 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131105) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13675 (by decide)]
  rfl

theorem aux13677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13677 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13677 (by decide)]
  rfl

theorem aux13679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13679 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13679 (by decide)]
  rfl

theorem aux13681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13681 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13681 (by decide)]
  rfl

theorem aux13683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13683 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 409600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409600) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13683 (by decide)]
  rfl

theorem aux13685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13685 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278560) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13685 (by decide)]
  rfl

theorem aux13687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13687 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13687 (by decide)]
  rfl

theorem aux13689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13689 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147488) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147488) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13689 (by decide)]
  rfl

theorem aux13691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13691 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13691 (by decide)]
  rfl

theorem aux13693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13693 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13693 (by decide)]
  rfl

theorem aux13695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13695 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13695 (by decide)]
  rfl

theorem aux13697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13697 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 409601) ∧ Paired.Projects G t B (PairedIndex.edgeSet 409601) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13697 (by decide)]
  rfl

theorem aux13699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13699 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278561) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278561) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13699 (by decide)]
  rfl

theorem aux13701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13701 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13701 (by decide)]
  rfl

theorem aux13703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13703 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147489) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147489) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13703 (by decide)]
  rfl

theorem aux13705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13705 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13705 (by decide)]
  rfl

theorem aux13707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13707 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 3]) pair_20 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13707 (by decide)]
  rfl

theorem aux13901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13901 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13901 (by decide)]
  rfl

theorem aux13903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13903 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 32) ∧ Paired.Projects G t B (PairedIndex.edgeSet 32) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13903 (by decide)]
  rfl

theorem aux13905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13905 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13905 (by decide)]
  rfl

theorem aux13907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13907 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 33) ∧ Paired.Projects G t B (PairedIndex.edgeSet 33) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13907 (by decide)]
  rfl

theorem aux13909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13909 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13909 (by decide)]
  rfl

theorem aux13911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13911 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572896) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13911 (by decide)]
  rfl

theorem aux13913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13913 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13913 (by decide)]
  rfl

theorem aux13915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13915 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1572897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572897) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13915 (by decide)]
  rfl

theorem aux13917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13917 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13917 (by decide)]
  rfl

theorem aux13919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13919 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064992) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064992) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13919 (by decide)]
  rfl

theorem aux13921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13921 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13921 (by decide)]
  rfl

theorem aux13923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13923 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1064993) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064993) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13923 (by decide)]
  rfl

theorem aux13925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13925 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13925 (by decide)]
  rfl

theorem aux13927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13927 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048608) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13927 (by decide)]
  rfl

theorem aux13929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13929 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13929 (by decide)]
  rfl

theorem aux13931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13931 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 1048609) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048609) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13931 (by decide)]
  rfl

theorem aux13933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13933 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13933 (by decide)]
  rfl

theorem aux13935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13935 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540704) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13935 (by decide)]
  rfl

theorem aux13937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13937 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13937 (by decide)]
  rfl

theorem aux13939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13939 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 540705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540705) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13939 (by decide)]
  rfl

theorem aux13941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13941 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13941 (by decide)]
  rfl

theorem aux13943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13943 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524320) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13943 (by decide)]
  rfl

theorem aux13945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13945 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13945 (by decide)]
  rfl

theorem aux13947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13947 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 524321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524321) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13947 (by decide)]
  rfl

theorem aux13949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13949 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13949 (by decide)]
  rfl

theorem aux13951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13951 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16416) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16416) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13951 (by decide)]
  rfl

theorem aux13953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13953 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13953 (by decide)]
  rfl

theorem aux13955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 13955 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 3, 4, 4, 4]) pair_20 (PairedIndex.edgeSet 16417) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16417) := by
  unfold v Attach111566.val Selector.valuation
  rw [Membership.selector 13955 (by decide)]
  rfl

end Section6Pilot.Assemble111566
