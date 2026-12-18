import Section6Pilot.Attach104099
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.PairedIndex
import Section6Pilot.Batch02
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble104099
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask104099 Attach104099 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def pair_0 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (1, true) | 2 => (2, false) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 1 | (2, false) => 2 | _ => 3
  left_inv := by decide
  right_inv := by decide

def pair_1 : Paired.Pairing where
  toFun := fun c => match c.val with | 0 => (0, true) | 1 => (2, false) | 2 => (1, true) | 3 => (2, true) | 4 => (0, false) | _ => (1, false)
  invFun := fun p => match (p.1.val, p.2) with | (0, false) => 4 | (0, true) => 0 | (1, false) => 5 | (1, true) => 2 | (2, false) => 1 | _ => 3
  left_inv := by decide
  right_inv := by decide

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 11644 then
    if k < 11583 then
      if k < 11275 then
        match k with
        | 615 => ordFull t A {1,3,5} {2,4,6} 0 4
        | 616 => ordFull t B {1,3,5} {2,4,6} 0 4
        | 617 => ordFull t A {2,4,6} {1,3,5} 0 3
        | 618 => ordFull t B {2,4,6} {1,3,5} 0 3
        | 5681 => Paired.Projects G t B (PairedIndex.edgeSet 663552)
        | 5683 => Paired.Projects G t A (PairedIndex.edgeSet 663552)
        | 5697 => Paired.Projects G t B (PairedIndex.edgeSet 532736)
        | 5699 => Paired.Projects G t A (PairedIndex.edgeSet 532736)
        | 5721 => Paired.Projects G t B (PairedIndex.edgeSet 139520)
        | 5723 => Paired.Projects G t A (PairedIndex.edgeSet 139520)
        | 5769 => Paired.Projects G t B (PairedIndex.edgeSet 657408)
        | 5771 => Paired.Projects G t A (PairedIndex.edgeSet 657408)
        | 5773 => Paired.Projects G t B (PairedIndex.edgeSet 526592)
        | 5775 => Paired.Projects G t A (PairedIndex.edgeSet 526592)
        | 5779 => Paired.Projects G t B (PairedIndex.edgeSet 133376)
        | 5781 => Paired.Projects G t A (PairedIndex.edgeSet 133376)
        | 9857 => Paired.Projects G t B (PairedIndex.edgeSet 534528)
        | 9859 => Paired.Projects G t A (PairedIndex.edgeSet 534528)
        | 9873 => Paired.Projects G t B (PairedIndex.edgeSet 532496)
        | 9875 => Paired.Projects G t A (PairedIndex.edgeSet 532496)
        | 9897 => Paired.Projects G t B (PairedIndex.edgeSet 526352)
        | 9899 => Paired.Projects G t A (PairedIndex.edgeSet 526352)
        | 9935 => Paired.Projects G t B (PairedIndex.edgeSet 141312)
        | 9937 => Paired.Projects G t A (PairedIndex.edgeSet 141312)
        | 9941 => Paired.Projects G t B (PairedIndex.edgeSet 139280)
        | 9943 => Paired.Projects G t A (PairedIndex.edgeSet 139280)
        | 9951 => Paired.Projects G t B (PairedIndex.edgeSet 133136)
        | 9953 => Paired.Projects G t A (PairedIndex.edgeSet 133136)
        | 11271 => Paired.Projects G t B (PairedIndex.edgeSet 665600)
        | 11273 => Paired.Projects G t A (PairedIndex.edgeSet 665600)
        | _ => False
      else
        match k with
        | 11275 => Paired.Projects G t B (PairedIndex.edgeSet 534784)
        | 11277 => Paired.Projects G t A (PairedIndex.edgeSet 534784)
        | 11281 => Paired.Projects G t B (PairedIndex.edgeSet 141568)
        | 11283 => Paired.Projects G t A (PairedIndex.edgeSet 141568)
        | 11291 => Paired.Projects G t B (PairedIndex.edgeSet 663568)
        | 11293 => Paired.Projects G t A (PairedIndex.edgeSet 663568)
        | 11295 => Paired.Projects G t B (PairedIndex.edgeSet 532752)
        | 11297 => Paired.Projects G t A (PairedIndex.edgeSet 532752)
        | 11301 => Paired.Projects G t B (PairedIndex.edgeSet 139536)
        | 11303 => Paired.Projects G t A (PairedIndex.edgeSet 139536)
        | 11325 => Paired.Projects G t B (PairedIndex.edgeSet 657424)
        | 11327 => Paired.Projects G t A (PairedIndex.edgeSet 657424)
        | 11329 => Paired.Projects G t B (PairedIndex.edgeSet 526608)
        | 11331 => Paired.Projects G t A (PairedIndex.edgeSet 526608)
        | 11335 => Paired.Projects G t B (PairedIndex.edgeSet 133392)
        | 11337 => Paired.Projects G t A (PairedIndex.edgeSet 133392)
        | 11569 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
        | 11570 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
        | 11571 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655360)
        | 11572 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655360)
        | 11573 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524544)
        | 11574 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524544)
        | 11575 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
        | 11576 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
        | 11577 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131328)
        | 11578 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131328)
        | 11579 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
        | 11580 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
        | 11581 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 256)
        | 11582 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 256)
        | _ => False
    else
      if k < 11613 then
        match k with
        | 11583 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10240)
        | 11584 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10240)
        | 11585 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 665600)
        | 11586 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 665600)
        | 11587 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534784)
        | 11588 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534784)
        | 11589 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534528)
        | 11590 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534528)
        | 11591 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141568)
        | 11592 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141568)
        | 11593 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141312)
        | 11594 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141312)
        | 11595 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10496)
        | 11596 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10496)
        | 11597 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8208)
        | 11598 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8208)
        | 11599 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663568)
        | 11600 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663568)
        | 11601 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532752)
        | 11602 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532752)
        | 11603 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532496)
        | 11604 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532496)
        | 11605 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139536)
        | 11606 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139536)
        | 11607 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139280)
        | 11608 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139280)
        | 11609 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8464)
        | 11610 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8464)
        | 11611 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192)
        | 11612 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192)
        | _ => False
      else
        match k with
        | 11613 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663552)
        | 11614 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663552)
        | 11615 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532736)
        | 11616 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532736)
        | 11617 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480)
        | 11618 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480)
        | 11619 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139520)
        | 11620 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139520)
        | 11621 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264)
        | 11622 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264)
        | 11623 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8448)
        | 11624 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8448)
        | 11625 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2064)
        | 11626 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2064)
        | 11627 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657424)
        | 11628 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657424)
        | 11629 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526608)
        | 11630 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526608)
        | 11631 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526352)
        | 11632 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526352)
        | 11633 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133392)
        | 11634 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133392)
        | 11635 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133136)
        | 11636 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133136)
        | 11637 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2320)
        | 11638 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2320)
        | 11639 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
        | 11640 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
        | 11641 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657408)
        | 11642 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657408)
        | 11643 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526592)
        | _ => False
  else
    if k < 11992 then
      if k < 11962 then
        match k with
        | 11644 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526592)
        | 11645 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
        | 11646 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
        | 11647 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133376)
        | 11648 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133376)
        | 11649 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
        | 11650 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
        | 11651 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2304)
        | 11652 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2304)
        | 11653 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
        | 11654 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
        | 11655 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655376)
        | 11656 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655376)
        | 11657 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524560)
        | 11658 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524560)
        | 11659 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
        | 11660 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
        | 11661 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131344)
        | 11662 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131344)
        | 11663 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
        | 11664 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
        | 11665 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 272)
        | 11666 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 272)
        | 11955 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0)
        | 11956 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0)
        | 11957 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10240)
        | 11958 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10240)
        | 11959 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8208)
        | 11960 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8208)
        | 11961 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192)
        | _ => False
      else
        match k with
        | 11962 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192)
        | 11963 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2064)
        | 11964 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2064)
        | 11965 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048)
        | 11966 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048)
        | 11967 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16)
        | 11968 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16)
        | 11969 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655360)
        | 11970 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655360)
        | 11971 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 665600)
        | 11972 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 665600)
        | 11973 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663568)
        | 11974 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663568)
        | 11975 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663552)
        | 11976 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663552)
        | 11977 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657424)
        | 11978 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657424)
        | 11979 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657408)
        | 11980 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657408)
        | 11981 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655376)
        | 11982 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655376)
        | 11983 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524544)
        | 11984 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524544)
        | 11985 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534784)
        | 11986 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534784)
        | 11987 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532752)
        | 11988 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532752)
        | 11989 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532736)
        | 11990 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532736)
        | 11991 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526608)
        | _ => False
    else
      if k < 12022 then
        match k with
        | 11992 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526608)
        | 11993 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526592)
        | 11994 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526592)
        | 11995 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524560)
        | 11996 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524560)
        | 11997 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288)
        | 11998 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288)
        | 11999 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534528)
        | 12000 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534528)
        | 12001 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532496)
        | 12002 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532496)
        | 12003 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480)
        | 12004 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480)
        | 12005 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526352)
        | 12006 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526352)
        | 12007 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336)
        | 12008 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336)
        | 12009 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304)
        | 12010 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304)
        | 12011 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131328)
        | 12012 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131328)
        | 12013 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141568)
        | 12014 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141568)
        | 12015 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139536)
        | 12016 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139536)
        | 12017 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139520)
        | 12018 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139520)
        | 12019 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133392)
        | 12020 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133392)
        | 12021 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133376)
        | _ => False
      else
        match k with
        | 12022 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133376)
        | 12023 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131344)
        | 12024 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131344)
        | 12025 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072)
        | 12026 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072)
        | 12027 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141312)
        | 12028 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141312)
        | 12029 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139280)
        | 12030 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139280)
        | 12031 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264)
        | 12032 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264)
        | 12033 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133136)
        | 12034 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133136)
        | 12035 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120)
        | 12036 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120)
        | 12037 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088)
        | 12038 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088)
        | 12039 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 256)
        | 12040 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 256)
        | 12041 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10496)
        | 12042 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10496)
        | 12043 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8464)
        | 12044 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8464)
        | 12045 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8448)
        | 12046 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8448)
        | 12047 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2320)
        | 12048 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2320)
        | 12049 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2304)
        | 12050 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2304)
        | 12051 => Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 272)
        | 12052 => Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 272)
        | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach104099.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 91) (hid : (if rev then 91 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 91 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104099.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 91) (hid : (if rev then 91 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 91 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104099.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 91) (hid : (if rev then 91 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 91 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104099.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 91)
    (hid : (if rev then 91 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 91 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach104099.val Selector.valuation
  rw [show (if rev then 91 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 91)
    (hid : (if rev then 91 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach104099.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (91 + k + 1) := by
  unfold v Attach104099.val Selector.valuation
  have hlen : 91 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 615 ↔ ordFull t A {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 615 (by decide)]
  rfl

private theorem aux616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 616 ↔ ordFull t B {1,3,5} {2,4,6} 0 4 := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 616 (by decide)]
  rfl

private theorem aux617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 617 ↔ ordFull t A {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 617 (by decide)]
  rfl

private theorem aux618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 618 ↔ ordFull t B {2,4,6} {1,3,5} 0 3 := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 618 (by decide)]
  rfl

private theorem aux5681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5681 ↔ Paired.Projects G t B (PairedIndex.edgeSet 663552) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5681 (by decide)]
  rfl

private theorem aux5683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5683 ↔ Paired.Projects G t A (PairedIndex.edgeSet 663552) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5683 (by decide)]
  rfl

private theorem aux5697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5697 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532736) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5697 (by decide)]
  rfl

private theorem aux5699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5699 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532736) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5699 (by decide)]
  rfl

private theorem aux5721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5721 ↔ Paired.Projects G t B (PairedIndex.edgeSet 139520) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5721 (by decide)]
  rfl

private theorem aux5723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5723 ↔ Paired.Projects G t A (PairedIndex.edgeSet 139520) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5723 (by decide)]
  rfl

private theorem aux5769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5769 ↔ Paired.Projects G t B (PairedIndex.edgeSet 657408) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5769 (by decide)]
  rfl

private theorem aux5771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5771 ↔ Paired.Projects G t A (PairedIndex.edgeSet 657408) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5771 (by decide)]
  rfl

private theorem aux5773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5773 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526592) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5773 (by decide)]
  rfl

private theorem aux5775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5775 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526592) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5775 (by decide)]
  rfl

private theorem aux5779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5779 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5779 (by decide)]
  rfl

private theorem aux5781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5781 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 5781 (by decide)]
  rfl

private theorem aux9857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9857 ↔ Paired.Projects G t B (PairedIndex.edgeSet 534528) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9857 (by decide)]
  rfl

private theorem aux9859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9859 ↔ Paired.Projects G t A (PairedIndex.edgeSet 534528) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9859 (by decide)]
  rfl

private theorem aux9873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9873 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9873 (by decide)]
  rfl

private theorem aux9875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9875 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9875 (by decide)]
  rfl

private theorem aux9897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9897 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526352) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9897 (by decide)]
  rfl

private theorem aux9899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9899 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526352) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9899 (by decide)]
  rfl

private theorem aux9935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9935 ↔ Paired.Projects G t B (PairedIndex.edgeSet 141312) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9935 (by decide)]
  rfl

private theorem aux9937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9937 ↔ Paired.Projects G t A (PairedIndex.edgeSet 141312) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9937 (by decide)]
  rfl

private theorem aux9941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9941 ↔ Paired.Projects G t B (PairedIndex.edgeSet 139280) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9941 (by decide)]
  rfl

private theorem aux9943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9943 ↔ Paired.Projects G t A (PairedIndex.edgeSet 139280) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9943 (by decide)]
  rfl

private theorem aux9951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9951 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133136) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9951 (by decide)]
  rfl

private theorem aux9953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9953 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133136) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 9953 (by decide)]
  rfl

private theorem aux11271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11271 ↔ Paired.Projects G t B (PairedIndex.edgeSet 665600) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11271 (by decide)]
  rfl

private theorem aux11273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11273 ↔ Paired.Projects G t A (PairedIndex.edgeSet 665600) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11273 (by decide)]
  rfl

private theorem aux11275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11275 ↔ Paired.Projects G t B (PairedIndex.edgeSet 534784) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11275 (by decide)]
  rfl

private theorem aux11277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11277 ↔ Paired.Projects G t A (PairedIndex.edgeSet 534784) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11277 (by decide)]
  rfl

private theorem aux11281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11281 ↔ Paired.Projects G t B (PairedIndex.edgeSet 141568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11281 (by decide)]
  rfl

private theorem aux11283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11283 ↔ Paired.Projects G t A (PairedIndex.edgeSet 141568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11283 (by decide)]
  rfl

private theorem aux11291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11291 ↔ Paired.Projects G t B (PairedIndex.edgeSet 663568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11291 (by decide)]
  rfl

private theorem aux11293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11293 ↔ Paired.Projects G t A (PairedIndex.edgeSet 663568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11293 (by decide)]
  rfl

private theorem aux11295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11295 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532752) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11295 (by decide)]
  rfl

private theorem aux11297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11297 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532752) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11297 (by decide)]
  rfl

private theorem aux11301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11301 ↔ Paired.Projects G t B (PairedIndex.edgeSet 139536) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11301 (by decide)]
  rfl

private theorem aux11303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11303 ↔ Paired.Projects G t A (PairedIndex.edgeSet 139536) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11303 (by decide)]
  rfl

private theorem aux11325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11325 ↔ Paired.Projects G t B (PairedIndex.edgeSet 657424) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11325 (by decide)]
  rfl

private theorem aux11327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11327 ↔ Paired.Projects G t A (PairedIndex.edgeSet 657424) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11327 (by decide)]
  rfl

private theorem aux11329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11329 ↔ Paired.Projects G t B (PairedIndex.edgeSet 526608) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11329 (by decide)]
  rfl

private theorem aux11331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11331 ↔ Paired.Projects G t A (PairedIndex.edgeSet 526608) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11331 (by decide)]
  rfl

private theorem aux11335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11335 ↔ Paired.Projects G t B (PairedIndex.edgeSet 133392) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11335 (by decide)]
  rfl

private theorem aux11337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11337 ↔ Paired.Projects G t A (PairedIndex.edgeSet 133392) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11337 (by decide)]
  rfl

private theorem aux11569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11569 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11569 (by decide)]
  rfl

private theorem aux11570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11570 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11570 (by decide)]
  rfl

private theorem aux11571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11571 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655360) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11571 (by decide)]
  rfl

private theorem aux11572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11572 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655360) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11572 (by decide)]
  rfl

private theorem aux11573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11573 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524544) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11573 (by decide)]
  rfl

private theorem aux11574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11574 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524544) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11574 (by decide)]
  rfl

private theorem aux11575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11575 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11575 (by decide)]
  rfl

private theorem aux11576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11576 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11576 (by decide)]
  rfl

private theorem aux11577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11577 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131328) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11577 (by decide)]
  rfl

private theorem aux11578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11578 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131328) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11578 (by decide)]
  rfl

private theorem aux11579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11579 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11579 (by decide)]
  rfl

private theorem aux11580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11580 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11580 (by decide)]
  rfl

private theorem aux11581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11581 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 256) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11581 (by decide)]
  rfl

private theorem aux11582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11582 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 256) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11582 (by decide)]
  rfl

private theorem aux11583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11583 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10240) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11583 (by decide)]
  rfl

private theorem aux11584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11584 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10240) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11584 (by decide)]
  rfl

private theorem aux11585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11585 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 665600) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11585 (by decide)]
  rfl

private theorem aux11586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11586 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 665600) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11586 (by decide)]
  rfl

private theorem aux11587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11587 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534784) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11587 (by decide)]
  rfl

private theorem aux11588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11588 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534784) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11588 (by decide)]
  rfl

private theorem aux11589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11589 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534528) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11589 (by decide)]
  rfl

private theorem aux11590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11590 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534528) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11590 (by decide)]
  rfl

private theorem aux11591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11591 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11591 (by decide)]
  rfl

private theorem aux11592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11592 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11592 (by decide)]
  rfl

private theorem aux11593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11593 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141312) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11593 (by decide)]
  rfl

private theorem aux11594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11594 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141312) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11594 (by decide)]
  rfl

private theorem aux11595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11595 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11595 (by decide)]
  rfl

private theorem aux11596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11596 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11596 (by decide)]
  rfl

private theorem aux11597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11597 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8208) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11597 (by decide)]
  rfl

private theorem aux11598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11598 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8208) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11598 (by decide)]
  rfl

private theorem aux11599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11599 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11599 (by decide)]
  rfl

private theorem aux11600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11600 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11600 (by decide)]
  rfl

private theorem aux11601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11601 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532752) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11601 (by decide)]
  rfl

private theorem aux11602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11602 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532752) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11602 (by decide)]
  rfl

private theorem aux11603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11603 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11603 (by decide)]
  rfl

private theorem aux11604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11604 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11604 (by decide)]
  rfl

private theorem aux11605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11605 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139536) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11605 (by decide)]
  rfl

private theorem aux11606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11606 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139536) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11606 (by decide)]
  rfl

private theorem aux11607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11607 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139280) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11607 (by decide)]
  rfl

private theorem aux11608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11608 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139280) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11608 (by decide)]
  rfl

private theorem aux11609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11609 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8464) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11609 (by decide)]
  rfl

private theorem aux11610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11610 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8464) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11610 (by decide)]
  rfl

private theorem aux11611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11611 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11611 (by decide)]
  rfl

private theorem aux11612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11612 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11612 (by decide)]
  rfl

private theorem aux11613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11613 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663552) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11613 (by decide)]
  rfl

private theorem aux11614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11614 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663552) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11614 (by decide)]
  rfl

private theorem aux11615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11615 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532736) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11615 (by decide)]
  rfl

private theorem aux11616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11616 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532736) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11616 (by decide)]
  rfl

private theorem aux11617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11617 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11617 (by decide)]
  rfl

private theorem aux11618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11618 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11618 (by decide)]
  rfl

private theorem aux11619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11619 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139520) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11619 (by decide)]
  rfl

private theorem aux11620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11620 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139520) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11620 (by decide)]
  rfl

private theorem aux11621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11621 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11621 (by decide)]
  rfl

private theorem aux11622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11622 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11622 (by decide)]
  rfl

private theorem aux11623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11623 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8448) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11623 (by decide)]
  rfl

private theorem aux11624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11624 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8448) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11624 (by decide)]
  rfl

private theorem aux11625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11625 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2064) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11625 (by decide)]
  rfl

private theorem aux11626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11626 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2064) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11626 (by decide)]
  rfl

private theorem aux11627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11627 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657424) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11627 (by decide)]
  rfl

private theorem aux11628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11628 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657424) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11628 (by decide)]
  rfl

private theorem aux11629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11629 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526608) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11629 (by decide)]
  rfl

private theorem aux11630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11630 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526608) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11630 (by decide)]
  rfl

private theorem aux11631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11631 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526352) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11631 (by decide)]
  rfl

private theorem aux11632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11632 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526352) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11632 (by decide)]
  rfl

private theorem aux11633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11633 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133392) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11633 (by decide)]
  rfl

private theorem aux11634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11634 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133392) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11634 (by decide)]
  rfl

private theorem aux11635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11635 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133136) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11635 (by decide)]
  rfl

private theorem aux11636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11636 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133136) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11636 (by decide)]
  rfl

private theorem aux11637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11637 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2320) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11637 (by decide)]
  rfl

private theorem aux11638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11638 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2320) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11638 (by decide)]
  rfl

private theorem aux11639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11639 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11639 (by decide)]
  rfl

private theorem aux11640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11640 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11640 (by decide)]
  rfl

private theorem aux11641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11641 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657408) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11641 (by decide)]
  rfl

private theorem aux11642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11642 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657408) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11642 (by decide)]
  rfl

private theorem aux11643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11643 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526592) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11643 (by decide)]
  rfl

private theorem aux11644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11644 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526592) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11644 (by decide)]
  rfl

private theorem aux11645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11645 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11645 (by decide)]
  rfl

private theorem aux11646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11646 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11646 (by decide)]
  rfl

private theorem aux11647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11647 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11647 (by decide)]
  rfl

private theorem aux11648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11648 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11648 (by decide)]
  rfl

private theorem aux11649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11649 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11649 (by decide)]
  rfl

private theorem aux11650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11650 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11650 (by decide)]
  rfl

private theorem aux11651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11651 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11651 (by decide)]
  rfl

private theorem aux11652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11652 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11652 (by decide)]
  rfl

private theorem aux11653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11653 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11653 (by decide)]
  rfl

private theorem aux11654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11654 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11654 (by decide)]
  rfl

private theorem aux11655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11655 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11655 (by decide)]
  rfl

private theorem aux11656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11656 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11656 (by decide)]
  rfl

private theorem aux11657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11657 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524560) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11657 (by decide)]
  rfl

private theorem aux11658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11658 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524560) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11658 (by decide)]
  rfl

private theorem aux11659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11659 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11659 (by decide)]
  rfl

private theorem aux11660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11660 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11660 (by decide)]
  rfl

private theorem aux11661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11661 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131344) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11661 (by decide)]
  rfl

private theorem aux11662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11662 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131344) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11662 (by decide)]
  rfl

private theorem aux11663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11663 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11663 (by decide)]
  rfl

private theorem aux11664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11664 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11664 (by decide)]
  rfl

private theorem aux11665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11665 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 272) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11665 (by decide)]
  rfl

private theorem aux11666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11666 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 272) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11666 (by decide)]
  rfl

private theorem aux11955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11955 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11955 (by decide)]
  rfl

private theorem aux11956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11956 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11956 (by decide)]
  rfl

private theorem aux11957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11957 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10240) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11957 (by decide)]
  rfl

private theorem aux11958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11958 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10240) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10240) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11958 (by decide)]
  rfl

private theorem aux11959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11959 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8208) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11959 (by decide)]
  rfl

private theorem aux11960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11960 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8208) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11960 (by decide)]
  rfl

private theorem aux11961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11961 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11961 (by decide)]
  rfl

private theorem aux11962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11962 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11962 (by decide)]
  rfl

private theorem aux11963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11963 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2064) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11963 (by decide)]
  rfl

private theorem aux11964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11964 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2064) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2064) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11964 (by decide)]
  rfl

private theorem aux11965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11965 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2048) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11965 (by decide)]
  rfl

private theorem aux11966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11966 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2048) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2048) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11966 (by decide)]
  rfl

private theorem aux11967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11967 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11967 (by decide)]
  rfl

private theorem aux11968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11968 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11968 (by decide)]
  rfl

private theorem aux11969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11969 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655360) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11969 (by decide)]
  rfl

private theorem aux11970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11970 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655360) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655360) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11970 (by decide)]
  rfl

private theorem aux11971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11971 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 665600) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11971 (by decide)]
  rfl

private theorem aux11972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11972 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 665600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 665600) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11972 (by decide)]
  rfl

private theorem aux11973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11973 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11973 (by decide)]
  rfl

private theorem aux11974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11974 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11974 (by decide)]
  rfl

private theorem aux11975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11975 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t B (PairedIndex.edgeSet 663552) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11975 (by decide)]
  rfl

private theorem aux11976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11976 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 663552) ∧ Paired.Projects G t A (PairedIndex.edgeSet 663552) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11976 (by decide)]
  rfl

private theorem aux11977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11977 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657424) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11977 (by decide)]
  rfl

private theorem aux11978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11978 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657424) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657424) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11978 (by decide)]
  rfl

private theorem aux11979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11979 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 657408) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11979 (by decide)]
  rfl

private theorem aux11980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11980 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 657408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 657408) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11980 (by decide)]
  rfl

private theorem aux11981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11981 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 655376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11981 (by decide)]
  rfl

private theorem aux11982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11982 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 655376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 655376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11982 (by decide)]
  rfl

private theorem aux11983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11983 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524544) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11983 (by decide)]
  rfl

private theorem aux11984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11984 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524544) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524544) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11984 (by decide)]
  rfl

private theorem aux11985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11985 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534784) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11985 (by decide)]
  rfl

private theorem aux11986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11986 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534784) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11986 (by decide)]
  rfl

private theorem aux11987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11987 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532752) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11987 (by decide)]
  rfl

private theorem aux11988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11988 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532752) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532752) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11988 (by decide)]
  rfl

private theorem aux11989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11989 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532736) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11989 (by decide)]
  rfl

private theorem aux11990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11990 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532736) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532736) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11990 (by decide)]
  rfl

private theorem aux11991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11991 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526608) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11991 (by decide)]
  rfl

private theorem aux11992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11992 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526608) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526608) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11992 (by decide)]
  rfl

private theorem aux11993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11993 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526592) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11993 (by decide)]
  rfl

private theorem aux11994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11994 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526592) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11994 (by decide)]
  rfl

private theorem aux11995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11995 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524560) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11995 (by decide)]
  rfl

private theorem aux11996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11996 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524560) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524560) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11996 (by decide)]
  rfl

private theorem aux11997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11997 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11997 (by decide)]
  rfl

private theorem aux11998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11998 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11998 (by decide)]
  rfl

private theorem aux11999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 11999 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 534528) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 11999 (by decide)]
  rfl

private theorem aux12000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12000 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 534528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 534528) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12000 (by decide)]
  rfl

private theorem aux12001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12001 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12001 (by decide)]
  rfl

private theorem aux12002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12002 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12002 (by decide)]
  rfl

private theorem aux12003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12003 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12003 (by decide)]
  rfl

private theorem aux12004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12004 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12004 (by decide)]
  rfl

private theorem aux12005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12005 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526352) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12005 (by decide)]
  rfl

private theorem aux12006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12006 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526352) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526352) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12006 (by decide)]
  rfl

private theorem aux12007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12007 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 526336) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12007 (by decide)]
  rfl

private theorem aux12008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12008 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 526336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 526336) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12008 (by decide)]
  rfl

private theorem aux12009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12009 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12009 (by decide)]
  rfl

private theorem aux12010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12010 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12010 (by decide)]
  rfl

private theorem aux12011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12011 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131328) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12011 (by decide)]
  rfl

private theorem aux12012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12012 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131328) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131328) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12012 (by decide)]
  rfl

private theorem aux12013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12013 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12013 (by decide)]
  rfl

private theorem aux12014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12014 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141568) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141568) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12014 (by decide)]
  rfl

private theorem aux12015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12015 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139536) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12015 (by decide)]
  rfl

private theorem aux12016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12016 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139536) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139536) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12016 (by decide)]
  rfl

private theorem aux12017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12017 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139520) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12017 (by decide)]
  rfl

private theorem aux12018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12018 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139520) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139520) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12018 (by decide)]
  rfl

private theorem aux12019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12019 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133392) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12019 (by decide)]
  rfl

private theorem aux12020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12020 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133392) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12020 (by decide)]
  rfl

private theorem aux12021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12021 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12021 (by decide)]
  rfl

private theorem aux12022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12022 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133376) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133376) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12022 (by decide)]
  rfl

private theorem aux12023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12023 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131344) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12023 (by decide)]
  rfl

private theorem aux12024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12024 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131344) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131344) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12024 (by decide)]
  rfl

private theorem aux12025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12025 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12025 (by decide)]
  rfl

private theorem aux12026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12026 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12026 (by decide)]
  rfl

private theorem aux12027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12027 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 141312) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12027 (by decide)]
  rfl

private theorem aux12028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12028 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 141312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 141312) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12028 (by decide)]
  rfl

private theorem aux12029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12029 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139280) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12029 (by decide)]
  rfl

private theorem aux12030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12030 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139280) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139280) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12030 (by decide)]
  rfl

private theorem aux12031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12031 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 139264) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12031 (by decide)]
  rfl

private theorem aux12032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12032 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 139264) ∧ Paired.Projects G t A (PairedIndex.edgeSet 139264) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12032 (by decide)]
  rfl

private theorem aux12033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12033 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133136) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12033 (by decide)]
  rfl

private theorem aux12034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12034 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133136) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133136) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12034 (by decide)]
  rfl

private theorem aux12035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12035 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 133120) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12035 (by decide)]
  rfl

private theorem aux12036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12036 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 133120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 133120) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12036 (by decide)]
  rfl

private theorem aux12037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12037 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12037 (by decide)]
  rfl

private theorem aux12038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12038 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12038 (by decide)]
  rfl

private theorem aux12039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12039 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 256) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12039 (by decide)]
  rfl

private theorem aux12040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12040 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 256) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12040 (by decide)]
  rfl

private theorem aux12041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12041 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t B (PairedIndex.edgeSet 10496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12041 (by decide)]
  rfl

private theorem aux12042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12042 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 10496) ∧ Paired.Projects G t A (PairedIndex.edgeSet 10496) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12042 (by decide)]
  rfl

private theorem aux12043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12043 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8464) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12043 (by decide)]
  rfl

private theorem aux12044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12044 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8464) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12044 (by decide)]
  rfl

private theorem aux12045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12045 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8448) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12045 (by decide)]
  rfl

private theorem aux12046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12046 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8448) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8448) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12046 (by decide)]
  rfl

private theorem aux12047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12047 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2320) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12047 (by decide)]
  rfl

private theorem aux12048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12048 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2320) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12048 (by decide)]
  rfl

private theorem aux12049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12049 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12049 (by decide)]
  rfl

private theorem aux12050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12050 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2304) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12050 (by decide)]
  rfl

private theorem aux12051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12051 ↔ Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 272) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12051 (by decide)]
  rfl

private theorem aux12052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 12052 ↔ Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 272) := by
  unfold v Attach104099.val Selector.valuation
  rw [Membership.selector 12052 (by decide)]
  rfl

private theorem c22 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : ¬ v t A B 6 → ¬ v t A B 11 → ¬ v t A B 60 → ¬ v t A B 70 → ¬ v t A B 81 → False := by
  have st : ∀ i ∈ Joint.decode 104, ∀ j ∈ Joint.decode 104, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 104, ∀ j ∈ Joint.decode 104, Census.bit 104099 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.hasBlockRaw 104) (fun p => Joint.decode 104 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [6, 11, 60, 70, 81] (by decide +kernel)
    (Family.exact_block t h.crit h.sep h.cut h.ha h.hb (Joint.decode 104) (by decide) st)

private theorem c46 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : ¬ v t A B 97 → ¬ v t A B 102 → ¬ v t A B 151 → ¬ v t A B 161 → ¬ v t A B 172 → False := by
  have st : ∀ i ∈ Joint.decode 104, ∀ j ∈ Joint.decode 104, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 104, ∀ j ∈ Joint.decode 104, Census.bit 104099 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 91) h.agree checked matched outB
    (RawIndex.hasBlockRaw 104) (fun p => Joint.decode 104 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [97, 102, 151, 161, 172] (by decide +kernel)
    (Family.exact_block t h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb (Joint.decode 104) (by decide) st)

private theorem c22340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 1 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 29 30 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 92 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 29 121 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 0 92 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 6 → ¬ v t A B 11 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 6 → ¬ v t A B 60 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 59 60 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 6 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 3, 4, 3, 3] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,4,1,2⟩) h (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 97 → ¬ v t A B 102 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 10 102 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 5 97 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 97 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 59 151 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 5 97 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 97 → ¬ v t A B 172 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 80 172 [0, 1, 2, 3, 4, 3, 3] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) true 5 97 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 21 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,5⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 20 21 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 112 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,5⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 20 112 [0, 1, 2, 0, 2, 1, 2] (TradeIndex.face ⟨0,3,1,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 36 → ¬ v t A B 46 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,2,6⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 35 36 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 127 → ¬ v t A B 137 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,2,6⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 35 127 [0, 1, 2, 1, 0, 1, 2] (TradeIndex.face ⟨0,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c22363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 46 → False := by
  intro p deny
  have mem := (aux615.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 45 46 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 69 → False := by
  intro p deny
  have mem := ((aux615.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 1 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 68 69 (by decide) rfl [0, 1, 2, 3, 2, 3, 2] rfl {3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux615.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {1,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 615 → ¬ v t A B 43 → False := by
  intro p deny
  have mem := ((aux615.mp p).2.1 5 (by decide)).2
  rw [show ({1,3,5} : Finset V).erase 5 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 42 43 (by decide) rfl [0, 1, 2, 1, 2, 3, 2] rfl {1,3} {2,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 41 → ¬ v t A B 615 → ¬ v t A B 46 → False := by
  intro p na615 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 45 46 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104099 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104099 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104099 0 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na615 (aux615.mpr hand)

private theorem c22373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 41 → ¬ v t A B 615 → ¬ v t A B 42 → False := by
  intro p na615 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 41 42 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {1,3,5} {2,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104099 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104099 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104099 0 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na615 (aux615.mpr hand)

private theorem c22374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 616 → ¬ v t A B 137 → False := by
  intro p deny
  have mem := (aux616.mp p).1
  rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 45 137 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 132 → ¬ v t A B 616 → ¬ v t A B 137 → False := by
  intro p na616 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,5} {2,4,6} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 40 132 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {1,3,5} {2,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({2,4,6} : Finset V).erase 4 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 45 137 (by decide) rfl [0, 1, 2, 1, 3, 1, 2] rfl {1,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104099 0 j = true → ∃ u ∈ ({2,4,6} : Finset V).erase j, Census.bit 104099 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({2,4,6} : Finset V), Census.bit 104099 0 j ≠ true → j = 4 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na616 (aux616.mpr hand)

private theorem c22385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 617 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := (aux617.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 41 → ¬ v t A B 617 → ¬ v t A B 66 → False := by
  intro p na617 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104099 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104099 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104099 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na617 (aux617.mpr hand)

private theorem c22396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 157 → False := by
  intro p deny
  have mem := (aux618.mp p).1
  rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 65 157 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 138 → False := by
  intro p deny
  have mem := ((aux618.mp p).2.1 2 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 2 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 46 138 (by decide) rfl [0, 1, 2, 1, 3, 1, 3] rfl {4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 618 → ¬ v t A B 133 → False := by
  intro p deny
  have mem := ((aux618.mp p).2.1 6 (by decide)).2
  rw [show ({2,4,6} : Finset V).erase 6 = {2,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 41 133 (by decide) rfl [0, 1, 2, 1, 2, 1, 3] rfl {2,4} {1,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c22405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 132 → ¬ v t A B 618 → ¬ v t A B 157 → False := by
  intro p na618 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {2,4,6} {1,3,5} 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 40 132 (by decide) rfl [0, 1, 2, 1, 2, 1, 2] rfl {2,4,6} {1,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,5} : Finset V).erase 3 = {1,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 65 157 (by decide) rfl [0, 1, 2, 3, 2, 1, 2] rfl {2,4,6} {1,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have no_end : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104099 0 j = true → ∃ u ∈ ({1,3,5} : Finset V).erase j, Census.bit 104099 0 u = true := by decide +kernel
    obtain ⟨w,hw,he⟩ := no_end j hj edge
    exact none w hw he
  · have only_ord : ∀ j ∈ ({1,3,5} : Finset V), Census.bit 104099 0 j ≠ true → j = 3 := by decide +kernel
    rw [only_ord j hj nonadj] at hand
    exact na618 (aux618.mpr hand)

private theorem c36334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5681 → ¬ v t A B 132 → ¬ v t A B 160 → False := by
  intro p
  have hpr := (aux5681.mp p) (PairedIndex.edgeSet 663552)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 663552 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 663552 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 663552) (PairedIndex.edgeSet 663552) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132, 160] (by decide +kernel) hpr

private theorem c36343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5683 → ¬ v t A B 41 → ¬ v t A B 69 → False := by
  intro p
  have hpr := (aux5683.mp p) (PairedIndex.edgeSet 663552)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 663552 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 663552 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 663552) (PairedIndex.edgeSet 663552) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41, 69] (by decide +kernel) hpr

private theorem c36400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5697 → ¬ v t A B 132 → ¬ v t A B 160 → False := by
  intro p
  have hpr := (aux5697.mp p) (PairedIndex.edgeSet 532736)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532736 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 532736 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532736) (PairedIndex.edgeSet 532736) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132, 160] (by decide +kernel) hpr

private theorem c36409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5699 → ¬ v t A B 41 → ¬ v t A B 69 → False := by
  intro p
  have hpr := (aux5699.mp p) (PairedIndex.edgeSet 532736)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532736 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 532736 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532736) (PairedIndex.edgeSet 532736) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41, 69] (by decide +kernel) hpr

private theorem c36486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5721 → ¬ v t A B 132 → ¬ v t A B 160 → False := by
  intro p
  have hpr := (aux5721.mp p) (PairedIndex.edgeSet 139520)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139520 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 139520 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139520) (PairedIndex.edgeSet 139520) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132, 160] (by decide +kernel) hpr

private theorem c36495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5723 → ¬ v t A B 41 → ¬ v t A B 69 → False := by
  intro p
  have hpr := (aux5723.mp p) (PairedIndex.edgeSet 139520)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139520 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 139520 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139520) (PairedIndex.edgeSet 139520) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41, 69] (by decide +kernel) hpr

private theorem c36718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5769 → ¬ v t A B 112 → ¬ v t A B 132 → ¬ v t A B 157 → False := by
  intro p
  have hpr := (aux5769.mp p) (PairedIndex.edgeSet 657408)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 657408 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 657408 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 657408) (PairedIndex.edgeSet 657408) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [112, 132, 157] (by decide +kernel) hpr

private theorem c36728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5771 → ¬ v t A B 21 → ¬ v t A B 41 → ¬ v t A B 66 → False := by
  intro p
  have hpr := (aux5771.mp p) (PairedIndex.edgeSet 657408)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 657408 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 657408 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 657408) (PairedIndex.edgeSet 657408) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [21, 41, 66] (by decide +kernel) hpr

private theorem c36738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5773 → ¬ v t A B 112 → ¬ v t A B 132 → ¬ v t A B 157 → False := by
  intro p
  have hpr := (aux5773.mp p) (PairedIndex.edgeSet 526592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 526592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 526592 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526592) (PairedIndex.edgeSet 526592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [112, 132, 157] (by decide +kernel) hpr

private theorem c36748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5775 → ¬ v t A B 21 → ¬ v t A B 41 → ¬ v t A B 66 → False := by
  intro p
  have hpr := (aux5775.mp p) (PairedIndex.edgeSet 526592)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 526592 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 526592 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526592) (PairedIndex.edgeSet 526592) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [21, 41, 66] (by decide +kernel) hpr

private theorem c36766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5779 → ¬ v t A B 112 → ¬ v t A B 132 → ¬ v t A B 157 → False := by
  intro p
  have hpr := (aux5779.mp p) (PairedIndex.edgeSet 133376)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133376 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 133376 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133376) (PairedIndex.edgeSet 133376) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [112, 132, 157] (by decide +kernel) hpr

private theorem c36776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 5781 → ¬ v t A B 21 → ¬ v t A B 41 → ¬ v t A B 66 → False := by
  intro p
  have hpr := (aux5781.mp p) (PairedIndex.edgeSet 133376)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133376 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 133376 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133376) (PairedIndex.edgeSet 133376) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [21, 41, 66] (by decide +kernel) hpr

private theorem c47774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9857 → ¬ v t A B 132 → ¬ v t A B 138 → False := by
  intro p
  have hpr := (aux9857.mp p) (PairedIndex.edgeSet 534528)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 534528 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 534528 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 534528) (PairedIndex.edgeSet 534528) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132, 138] (by decide +kernel) hpr

private theorem c47783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9859 → ¬ v t A B 41 → ¬ v t A B 47 → False := by
  intro p
  have hpr := (aux9859.mp p) (PairedIndex.edgeSet 534528)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 534528 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 534528 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 534528) (PairedIndex.edgeSet 534528) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41, 47] (by decide +kernel) hpr

private theorem c47840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9873 → ¬ v t A B 132 → ¬ v t A B 138 → False := by
  intro p
  have hpr := (aux9873.mp p) (PairedIndex.edgeSet 532496)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532496 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 532496 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532496) (PairedIndex.edgeSet 532496) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132, 138] (by decide +kernel) hpr

private theorem c47849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9875 → ¬ v t A B 41 → ¬ v t A B 47 → False := by
  intro p
  have hpr := (aux9875.mp p) (PairedIndex.edgeSet 532496)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532496 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 532496 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532496) (PairedIndex.edgeSet 532496) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41, 47] (by decide +kernel) hpr

private theorem c47926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9897 → ¬ v t A B 132 → ¬ v t A B 138 → False := by
  intro p
  have hpr := (aux9897.mp p) (PairedIndex.edgeSet 526352)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 526352 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 526352 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526352) (PairedIndex.edgeSet 526352) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132, 138] (by decide +kernel) hpr

private theorem c47935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9899 → ¬ v t A B 41 → ¬ v t A B 47 → False := by
  intro p
  have hpr := (aux9899.mp p) (PairedIndex.edgeSet 526352)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 526352 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 4) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 526352 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526352) (PairedIndex.edgeSet 526352) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41, 47] (by decide +kernel) hpr

private theorem c48086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9935 → ¬ v t A B 127 → ¬ v t A B 132 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux9935.mp p) (PairedIndex.edgeSet 141312)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 141312 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 141312 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 141312) (PairedIndex.edgeSet 141312) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 132, 137] (by decide +kernel) hpr

private theorem c48096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9937 → ¬ v t A B 36 → ¬ v t A B 41 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux9937.mp p) (PairedIndex.edgeSet 141312)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 141312 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 141312 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 141312) (PairedIndex.edgeSet 141312) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 41, 46] (by decide +kernel) hpr

private theorem c48114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9941 → ¬ v t A B 127 → ¬ v t A B 132 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux9941.mp p) (PairedIndex.edgeSet 139280)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139280 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 139280 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139280) (PairedIndex.edgeSet 139280) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 132, 137] (by decide +kernel) hpr

private theorem c48124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9943 → ¬ v t A B 36 → ¬ v t A B 41 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux9943.mp p) (PairedIndex.edgeSet 139280)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139280 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 139280 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139280) (PairedIndex.edgeSet 139280) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 41, 46] (by decide +kernel) hpr

private theorem c48166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9951 → ¬ v t A B 127 → ¬ v t A B 132 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux9951.mp p) (PairedIndex.edgeSet 133136)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133136 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 133136 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133136) (PairedIndex.edgeSet 133136) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 132, 137] (by decide +kernel) hpr

private theorem c48176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 9953 → ¬ v t A B 36 → ¬ v t A B 41 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux9953.mp p) (PairedIndex.edgeSet 133136)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133136 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 133136 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133136) (PairedIndex.edgeSet 133136) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 41, 46] (by decide +kernel) hpr

private theorem c51812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11271 → ¬ v t A B 112 → ¬ v t A B 157 → False := by
  intro p
  have hpr := (aux11271.mp p) (PairedIndex.edgeSet 657408)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 657408 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 657408 8192)
    (fun q => Paired.Supports (PairedIndex.edgeSet 665600) (PairedIndex.edgeSet 657408) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [112, 157] (by decide +kernel) hpr

private theorem c51818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11271 → ¬ v t A B 127 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux11271.mp p) (PairedIndex.edgeSet 141312)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 141312 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 141312 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 665600) (PairedIndex.edgeSet 141312) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 137] (by decide +kernel) hpr

private theorem c51829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11273 → ¬ v t A B 21 → ¬ v t A B 66 → False := by
  intro p
  have hpr := (aux11273.mp p) (PairedIndex.edgeSet 657408)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 657408 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 657408 8192)
    (fun q => Paired.Supports (PairedIndex.edgeSet 665600) (PairedIndex.edgeSet 657408) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [21, 66] (by decide +kernel) hpr

private theorem c51835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11273 → ¬ v t A B 36 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux11273.mp p) (PairedIndex.edgeSet 141312)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 141312 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 141312 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 665600) (PairedIndex.edgeSet 141312) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 46] (by decide +kernel) hpr

private theorem c51844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11275 → ¬ v t A B 132 → False := by
  intro p
  have hpr := (aux11275.mp p) (PairedIndex.edgeSet 534784)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 534784 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 534784 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 534784) (PairedIndex.edgeSet 534784) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132] (by decide +kernel) hpr

private theorem c51852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11275 → ¬ v t A B 133 → False := by
  intro p
  have hpr := (aux11275.mp p) (PairedIndex.edgeSet 10496)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 10496 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 10496 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 534784) (PairedIndex.edgeSet 10496) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [133] (by decide +kernel) hpr

private theorem c51861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11277 → ¬ v t A B 41 → False := by
  intro p
  have hpr := (aux11277.mp p) (PairedIndex.edgeSet 534784)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 534784 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 534784 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 534784) (PairedIndex.edgeSet 534784) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41] (by decide +kernel) hpr

private theorem c51869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11277 → ¬ v t A B 42 → False := by
  intro p
  have hpr := (aux11277.mp p) (PairedIndex.edgeSet 10496)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 10496 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 10496 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 534784) (PairedIndex.edgeSet 10496) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [42] (by decide +kernel) hpr

private theorem c51883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11281 → ¬ v t A B 127 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux11281.mp p) (PairedIndex.edgeSet 141312)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 141312 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 141312 256)
    (fun q => Paired.Supports (PairedIndex.edgeSet 141568) (PairedIndex.edgeSet 141312) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 137] (by decide +kernel) hpr

private theorem c51890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11281 → ¬ v t A B 133 → False := by
  intro p
  have hpr := (aux11281.mp p) (PairedIndex.edgeSet 10496)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 10496 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 10496 131072)
    (fun q => Paired.Supports (PairedIndex.edgeSet 141568) (PairedIndex.edgeSet 10496) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [133] (by decide +kernel) hpr

private theorem c51900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11283 → ¬ v t A B 36 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux11283.mp p) (PairedIndex.edgeSet 141312)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 141312 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 141312 256)
    (fun q => Paired.Supports (PairedIndex.edgeSet 141568) (PairedIndex.edgeSet 141312) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 46] (by decide +kernel) hpr

private theorem c51907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11283 → ¬ v t A B 42 → False := by
  intro p
  have hpr := (aux11283.mp p) (PairedIndex.edgeSet 10496)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 10496 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 10496 131072)
    (fun q => Paired.Supports (PairedIndex.edgeSet 141568) (PairedIndex.edgeSet 10496) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [42] (by decide +kernel) hpr

private theorem c51933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11291 → ¬ v t A B 160 → False := by
  intro p
  have hpr := (aux11291.mp p) (PairedIndex.edgeSet 663552)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 663552 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 663552 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 663568) (PairedIndex.edgeSet 663552) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [160] (by decide +kernel) hpr

private theorem c51940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11291 → ¬ v t A B 127 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux11291.mp p) (PairedIndex.edgeSet 139280)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139280 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 139280 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 663568) (PairedIndex.edgeSet 139280) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 137] (by decide +kernel) hpr

private theorem c51949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11293 → ¬ v t A B 41 → False := by
  intro p
  have hpr := (aux11293.mp p) (PairedIndex.edgeSet 663568)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 663568 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 663568 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 663568) (PairedIndex.edgeSet 663568) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41] (by decide +kernel) hpr

private theorem c51957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11293 → ¬ v t A B 36 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux11293.mp p) (PairedIndex.edgeSet 139280)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139280 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 139280 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 663568) (PairedIndex.edgeSet 139280) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 46] (by decide +kernel) hpr

private theorem c51966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11295 → ¬ v t A B 132 → False := by
  intro p
  have hpr := (aux11295.mp p) (PairedIndex.edgeSet 532752)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532752 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 532752 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532752) (PairedIndex.edgeSet 532752) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132] (by decide +kernel) hpr

private theorem c51967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11295 → ¬ v t A B 160 → False := by
  intro p
  have hpr := (aux11295.mp p) (PairedIndex.edgeSet 532736)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532736 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 532736 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532752) (PairedIndex.edgeSet 532736) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [160] (by decide +kernel) hpr

private theorem c51983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11297 → ¬ v t A B 41 → False := by
  intro p
  have hpr := (aux11297.mp p) (PairedIndex.edgeSet 532752)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 532752 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 532752 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532752) (PairedIndex.edgeSet 532752) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41] (by decide +kernel) hpr

private theorem c51991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11297 → ¬ v t A B 42 → False := by
  intro p
  have hpr := (aux11297.mp p) (PairedIndex.edgeSet 8464)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 8464 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 8464 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 532752) (PairedIndex.edgeSet 8464) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [42] (by decide +kernel) hpr

private theorem c52005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11301 → ¬ v t A B 160 → False := by
  intro p
  have hpr := (aux11301.mp p) (PairedIndex.edgeSet 139520)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139520 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 139520 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139536) (PairedIndex.edgeSet 139520) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [160] (by decide +kernel) hpr

private theorem c52006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11301 → ¬ v t A B 127 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux11301.mp p) (PairedIndex.edgeSet 139280)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139280 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 139280 256)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139536) (PairedIndex.edgeSet 139280) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 137] (by decide +kernel) hpr

private theorem c52023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11303 → ¬ v t A B 36 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux11303.mp p) (PairedIndex.edgeSet 139280)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 139280 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 139280 256)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139536) (PairedIndex.edgeSet 139280) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 46] (by decide +kernel) hpr

private theorem c52029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11303 → ¬ v t A B 42 → False := by
  intro p
  have hpr := (aux11303.mp p) (PairedIndex.edgeSet 8464)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 8464 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 8464 131072)
    (fun q => Paired.Supports (PairedIndex.edgeSet 139536) (PairedIndex.edgeSet 8464) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [42] (by decide +kernel) hpr

private theorem c52107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11325 → ¬ v t A B 112 → ¬ v t A B 157 → False := by
  intro p
  have hpr := (aux11325.mp p) (PairedIndex.edgeSet 657408)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 657408 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 657408 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 657424) (PairedIndex.edgeSet 657408) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [112, 157] (by decide +kernel) hpr

private theorem c52114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11325 → ¬ v t A B 127 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux11325.mp p) (PairedIndex.edgeSet 133136)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133136 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 133136 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 657424) (PairedIndex.edgeSet 133136) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 137] (by decide +kernel) hpr

private theorem c52124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11327 → ¬ v t A B 21 → ¬ v t A B 66 → False := by
  intro p
  have hpr := (aux11327.mp p) (PairedIndex.edgeSet 657408)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 657408 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 657408 16)
    (fun q => Paired.Supports (PairedIndex.edgeSet 657424) (PairedIndex.edgeSet 657408) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [21, 66] (by decide +kernel) hpr

private theorem c52131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11327 → ¬ v t A B 36 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux11327.mp p) (PairedIndex.edgeSet 133136)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133136 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 133136 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 657424) (PairedIndex.edgeSet 133136) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 46] (by decide +kernel) hpr

private theorem c52140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11329 → ¬ v t A B 132 → False := by
  intro p
  have hpr := (aux11329.mp p) (PairedIndex.edgeSet 526608)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 526608 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 526608 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526608) (PairedIndex.edgeSet 526608) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [132] (by decide +kernel) hpr

private theorem c52148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11329 → ¬ v t A B 133 → False := by
  intro p
  have hpr := (aux11329.mp p) (PairedIndex.edgeSet 2320)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 2320 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 2320 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526608) (PairedIndex.edgeSet 2320) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [133] (by decide +kernel) hpr

private theorem c52157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11331 → ¬ v t A B 41 → False := by
  intro p
  have hpr := (aux11331.mp p) (PairedIndex.edgeSet 526608)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 526608 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 526608 0)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526608) (PairedIndex.edgeSet 526608) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [41] (by decide +kernel) hpr

private theorem c52165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11331 → ¬ v t A B 42 → False := by
  intro p
  have hpr := (aux11331.mp p) (PairedIndex.edgeSet 2320)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 2320 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 2320 524288)
    (fun q => Paired.Supports (PairedIndex.edgeSet 526608) (PairedIndex.edgeSet 2320) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [42] (by decide +kernel) hpr

private theorem c52180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11335 → ¬ v t A B 127 → ¬ v t A B 137 → False := by
  intro p
  have hpr := (aux11335.mp p) (PairedIndex.edgeSet 133136)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133136 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 133136 256)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133392) (PairedIndex.edgeSet 133136) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [127, 137] (by decide +kernel) hpr

private theorem c52186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11335 → ¬ v t A B 133 → False := by
  intro p
  have hpr := (aux11335.mp p) (PairedIndex.edgeSet 2320)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 2320 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 91) h.agree checked matched outB
    (PairedIndex.pairedSuppRaw 2320 131072)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133392) (PairedIndex.edgeSet 2320) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [133] (by decide +kernel) hpr

private theorem c52197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11337 → ¬ v t A B 36 → ¬ v t A B 46 → False := by
  intro p
  have hpr := (aux11337.mp p) (PairedIndex.edgeSet 133136)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 133136 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | 5 => 1 | _ => 2) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 133136 256)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133392) (PairedIndex.edgeSet 133136) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [36, 46] (by decide +kernel) hpr

private theorem c52203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11337 → ¬ v t A B 42 → False := by
  intro p
  have hpr := (aux11337.mp p) (PairedIndex.edgeSet 2320)
    (PairedIndex.edgeSet_subset (by decide +kernel))
    (PairedIndex.indep_of_comp h.agree 2320 (fun (i : Fin 7) => match i.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 1 | _ => 6) (by decide +kernel) (by decide +kernel))
  exact RawFast.positive_of_rawFast (off := 0) h.agree checked matched outA
    (PairedIndex.pairedSuppRaw 2320 131072)
    (fun q => Paired.Supports (PairedIndex.edgeSet 133392) (PairedIndex.edgeSet 2320) q)
    (fun _ _ ok hs => PairedIndex.pairedSuppRaw_sound ok (by decide +kernel) hs)
    [42] (by decide +kernel) hpr

private theorem c52779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11569 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11569.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11570 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11570.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11571 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11571.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11572 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11572.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11573 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11573.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11574 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11574.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11575 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11575.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11576 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11576.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11577 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11577.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11578 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11578.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11579 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11579.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11580 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11580.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11581 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11581.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11582 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11582.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11583 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11583.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11584 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11584.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11585 → ¬ v t A B 11271 → False := by
  intro p deny
  exact deny (aux11271.mpr (aux11585.mp p).2)

private theorem c52886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11586 → ¬ v t A B 11273 → False := by
  intro p deny
  exact deny (aux11273.mpr (aux11586.mp p).2)

private theorem c52887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11587 → ¬ v t A B 11275 → False := by
  intro p deny
  exact deny (aux11275.mpr (aux11587.mp p).2)

private theorem c52888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11588 → ¬ v t A B 11277 → False := by
  intro p deny
  exact deny (aux11277.mpr (aux11588.mp p).2)

private theorem c52890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11589 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux11589.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11590 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11590.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11591 → ¬ v t A B 11281 → False := by
  intro p deny
  exact deny (aux11281.mpr (aux11591.mp p).2)

private theorem c52894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11592 → ¬ v t A B 11283 → False := by
  intro p deny
  exact deny (aux11283.mpr (aux11592.mp p).2)

private theorem c52896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11593 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11593.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11594 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11594.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11595 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11595.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11596 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11596.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11597 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11597.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11598 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11598.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11599 → ¬ v t A B 11291 → False := by
  intro p deny
  exact deny (aux11291.mpr (aux11599.mp p).2)

private theorem c52912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11600 → ¬ v t A B 11293 → False := by
  intro p deny
  exact deny (aux11293.mpr (aux11600.mp p).2)

private theorem c52913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11601 → ¬ v t A B 11295 → False := by
  intro p deny
  exact deny (aux11295.mpr (aux11601.mp p).2)

private theorem c52914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11602 → ¬ v t A B 11297 → False := by
  intro p deny
  exact deny (aux11297.mpr (aux11602.mp p).2)

private theorem c52916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11603 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux11603.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11604 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11604.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11605 → ¬ v t A B 11301 → False := by
  intro p deny
  exact deny (aux11301.mpr (aux11605.mp p).2)

private theorem c52920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11606 → ¬ v t A B 11303 → False := by
  intro p deny
  exact deny (aux11303.mpr (aux11606.mp p).2)

private theorem c52922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11607 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11607.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11608 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11608.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11609 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11609.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11610 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11610.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11611 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11611.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11612 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11612.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11613 → ¬ v t A B 5681 → False := by
  intro p deny
  exact deny (aux5681.mpr (aux11613.mp p).2)

private theorem c52947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11614 → ¬ v t A B 5683 → False := by
  intro p deny
  exact deny (aux5683.mpr (aux11614.mp p).2)

private theorem c52949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11615 → ¬ v t A B 5697 → False := by
  intro p deny
  exact deny (aux5697.mpr (aux11615.mp p).2)

private theorem c52951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11616 → ¬ v t A B 5699 → False := by
  intro p deny
  exact deny (aux5699.mpr (aux11616.mp p).2)

private theorem c52956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11617 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux11617.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11618 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11618.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11619 → ¬ v t A B 5721 → False := by
  intro p deny
  exact deny (aux5721.mpr (aux11619.mp p).2)

private theorem c52963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11620 → ¬ v t A B 5723 → False := by
  intro p deny
  exact deny (aux5723.mpr (aux11620.mp p).2)

private theorem c52968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11621 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11621.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11622 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11622.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11623 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11623.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11624 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11624.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11625 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11625.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11626 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11626.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11627 → ¬ v t A B 11325 → False := by
  intro p deny
  exact deny (aux11325.mpr (aux11627.mp p).2)

private theorem c52990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11628 → ¬ v t A B 11327 → False := by
  intro p deny
  exact deny (aux11327.mpr (aux11628.mp p).2)

private theorem c52991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11629 → ¬ v t A B 11329 → False := by
  intro p deny
  exact deny (aux11329.mpr (aux11629.mp p).2)

private theorem c52992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11630 → ¬ v t A B 11331 → False := by
  intro p deny
  exact deny (aux11331.mpr (aux11630.mp p).2)

private theorem c52994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11631 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux11631.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11632 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11632.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c52997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11633 → ¬ v t A B 11335 → False := by
  intro p deny
  exact deny (aux11335.mpr (aux11633.mp p).2)

private theorem c52998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11634 → ¬ v t A B 11337 → False := by
  intro p deny
  exact deny (aux11337.mpr (aux11634.mp p).2)

private theorem c53000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11635 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11635.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11636 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11636.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11637 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11637.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11638 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11638.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11639 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11639.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11640 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11640.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11641 → ¬ v t A B 5769 → False := by
  intro p deny
  exact deny (aux5769.mpr (aux11641.mp p).2)

private theorem c53025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11642 → ¬ v t A B 5771 → False := by
  intro p deny
  exact deny (aux5771.mpr (aux11642.mp p).2)

private theorem c53027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11643 → ¬ v t A B 5773 → False := by
  intro p deny
  exact deny (aux5773.mpr (aux11643.mp p).2)

private theorem c53029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11644 → ¬ v t A B 5775 → False := by
  intro p deny
  exact deny (aux5775.mpr (aux11644.mp p).2)

private theorem c53034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11645 → ¬ v t A B 46 → False := by
  intro p deny
  have hsw := (aux11645.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 45 46 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11646 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11646.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11647 → ¬ v t A B 5779 → False := by
  intro p deny
  exact deny (aux5779.mpr (aux11647.mp p).2)

private theorem c53041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11648 → ¬ v t A B 5781 → False := by
  intro p deny
  exact deny (aux5781.mpr (aux11648.mp p).2)

private theorem c53046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11649 → ¬ v t A B 47 → False := by
  intro p deny
  have hsw := (aux11649.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 46 47 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11650 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11650.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11651 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11651.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11652 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11652.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11653 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11653.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11654 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11654.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11655 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11655.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11656 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11656.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11657 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11657.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11658 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11658.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11659 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11659.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11660 → ¬ v t A B 137 → False := by
  intro p deny
  have hsw := (aux11660.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 45 137 [0, 1, 2, 1, 3, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11661 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11661.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11662 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11662.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11663 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11663.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11664 → ¬ v t A B 138 → False := by
  intro p deny
  have hsw := (aux11664.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 46 138 [0, 1, 2, 1, 3, 1, 3] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11665 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11665.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11666 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11666.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_0 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 1, 3] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 42 → ¬ v t A B 11569 → ¬ v t A B 11571 → ¬ v t A B 11573 → ¬ v t A B 11575 → ¬ v t A B 11577 → ¬ v t A B 11579 → ¬ v t A B 11581 → ¬ v t A B 11583 → ¬ v t A B 11585 → ¬ v t A B 11587 → ¬ v t A B 11589 → ¬ v t A B 11591 → ¬ v t A B 11593 → ¬ v t A B 11595 → ¬ v t A B 11597 → ¬ v t A B 11599 → ¬ v t A B 11601 → ¬ v t A B 11603 → ¬ v t A B 11605 → ¬ v t A B 11607 → ¬ v t A B 11609 → ¬ v t A B 11611 → ¬ v t A B 11613 → ¬ v t A B 11615 → ¬ v t A B 11617 → ¬ v t A B 11619 → ¬ v t A B 11621 → ¬ v t A B 11623 → ¬ v t A B 11625 → ¬ v t A B 11627 → ¬ v t A B 11629 → ¬ v t A B 11631 → ¬ v t A B 11633 → ¬ v t A B 11635 → ¬ v t A B 11637 → ¬ v t A B 11639 → ¬ v t A B 11641 → ¬ v t A B 11643 → ¬ v t A B 11645 → ¬ v t A B 11647 → ¬ v t A B 11649 → ¬ v t A B 11651 → ¬ v t A B 11653 → ¬ v t A B 11655 → ¬ v t A B 11657 → ¬ v t A B 11659 → ¬ v t A B 11661 → ¬ v t A B 11663 → ¬ v t A B 11665 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 2, 1, 2, 1, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 2, 1, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 11569), (655360, 11571), (524544, 11573), (524288, 11575), (131328, 11577), (131072, 11579), (256, 11581), (10240, 11583), (665600, 11585), (534784, 11587), (534528, 11589), (141568, 11591), (141312, 11593), (10496, 11595), (8208, 11597), (663568, 11599), (532752, 11601), (532496, 11603), (139536, 11605), (139280, 11607), (8464, 11609), (8192, 11611), (663552, 11613), (532736, 11615), (532480, 11617), (139520, 11619), (139264, 11621), (8448, 11623), (2064, 11625), (657424, 11627), (526608, 11629), (526352, 11631), (133392, 11633), (133136, 11635), (2320, 11637), (2048, 11639), (657408, 11641), (526592, 11643), (526336, 11645), (133376, 11647), (133120, 11649), (2304, 11651), (16, 11653), (655376, 11655), (524560, 11657), (524304, 11659), (131344, 11661), (131088, 11663), (272, 11665)]
    (RawFast.sound_cons (P := P) aux11569.mpr (RawFast.sound_cons (P := P) aux11571.mpr (RawFast.sound_cons (P := P) aux11573.mpr (RawFast.sound_cons (P := P) aux11575.mpr (RawFast.sound_cons (P := P) aux11577.mpr (RawFast.sound_cons (P := P) aux11579.mpr (RawFast.sound_cons (P := P) aux11581.mpr (RawFast.sound_cons (P := P) aux11583.mpr (RawFast.sound_cons (P := P) aux11585.mpr (RawFast.sound_cons (P := P) aux11587.mpr (RawFast.sound_cons (P := P) aux11589.mpr (RawFast.sound_cons (P := P) aux11591.mpr (RawFast.sound_cons (P := P) aux11593.mpr (RawFast.sound_cons (P := P) aux11595.mpr (RawFast.sound_cons (P := P) aux11597.mpr (RawFast.sound_cons (P := P) aux11599.mpr (RawFast.sound_cons (P := P) aux11601.mpr (RawFast.sound_cons (P := P) aux11603.mpr (RawFast.sound_cons (P := P) aux11605.mpr (RawFast.sound_cons (P := P) aux11607.mpr (RawFast.sound_cons (P := P) aux11609.mpr (RawFast.sound_cons (P := P) aux11611.mpr (RawFast.sound_cons (P := P) aux11613.mpr (RawFast.sound_cons (P := P) aux11615.mpr (RawFast.sound_cons (P := P) aux11617.mpr (RawFast.sound_cons (P := P) aux11619.mpr (RawFast.sound_cons (P := P) aux11621.mpr (RawFast.sound_cons (P := P) aux11623.mpr (RawFast.sound_cons (P := P) aux11625.mpr (RawFast.sound_cons (P := P) aux11627.mpr (RawFast.sound_cons (P := P) aux11629.mpr (RawFast.sound_cons (P := P) aux11631.mpr (RawFast.sound_cons (P := P) aux11633.mpr (RawFast.sound_cons (P := P) aux11635.mpr (RawFast.sound_cons (P := P) aux11637.mpr (RawFast.sound_cons (P := P) aux11639.mpr (RawFast.sound_cons (P := P) aux11641.mpr (RawFast.sound_cons (P := P) aux11643.mpr (RawFast.sound_cons (P := P) aux11645.mpr (RawFast.sound_cons (P := P) aux11647.mpr (RawFast.sound_cons (P := P) aux11649.mpr (RawFast.sound_cons (P := P) aux11651.mpr (RawFast.sound_cons (P := P) aux11653.mpr (RawFast.sound_cons (P := P) aux11655.mpr (RawFast.sound_cons (P := P) aux11657.mpr (RawFast.sound_cons (P := P) aux11659.mpr (RawFast.sound_cons (P := P) aux11661.mpr (RawFast.sound_cons (P := P) aux11663.mpr (RawFast.sound_cons (P := P) aux11665.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [11569, 11571, 11573, 11575, 11577, 11579, 11581, 11583, 11585, 11587, 11589, 11591, 11593, 11595, 11597, 11599, 11601, 11603, 11605, 11607, 11609, 11611, 11613, 11615, 11617, 11619, 11621, 11623, 11625, 11627, 11629, 11631, 11633, 11635, 11637, 11639, 11641, 11643, 11645, 11647, 11649, 11651, 11653, 11655, 11657, 11659, 11661, 11663, 11665] (by decide +kernel)

private theorem c53112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 133 → ¬ v t A B 11570 → ¬ v t A B 11572 → ¬ v t A B 11574 → ¬ v t A B 11576 → ¬ v t A B 11578 → ¬ v t A B 11580 → ¬ v t A B 11582 → ¬ v t A B 11584 → ¬ v t A B 11586 → ¬ v t A B 11588 → ¬ v t A B 11590 → ¬ v t A B 11592 → ¬ v t A B 11594 → ¬ v t A B 11596 → ¬ v t A B 11598 → ¬ v t A B 11600 → ¬ v t A B 11602 → ¬ v t A B 11604 → ¬ v t A B 11606 → ¬ v t A B 11608 → ¬ v t A B 11610 → ¬ v t A B 11612 → ¬ v t A B 11614 → ¬ v t A B 11616 → ¬ v t A B 11618 → ¬ v t A B 11620 → ¬ v t A B 11622 → ¬ v t A B 11624 → ¬ v t A B 11626 → ¬ v t A B 11628 → ¬ v t A B 11630 → ¬ v t A B 11632 → ¬ v t A B 11634 → ¬ v t A B 11636 → ¬ v t A B 11638 → ¬ v t A B 11640 → ¬ v t A B 11642 → ¬ v t A B 11644 → ¬ v t A B 11646 → ¬ v t A B 11648 → ¬ v t A B 11650 → ¬ v t A B 11652 → ¬ v t A B 11654 → ¬ v t A B 11656 → ¬ v t A B 11658 → ¬ v t A B 11660 → ¬ v t A B 11662 → ¬ v t A B 11664 → ¬ v t A B 11666 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 1, 3]) pair_0 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 41 133 [0, 1, 2, 1, 2, 1, 3] (blocks (IndexBasic.read [0, 1, 2, 1, 2, 1, 3])) (by decide) rfl rfl rfl).mp p)
    [(0, 11570), (655360, 11572), (524544, 11574), (524288, 11576), (131328, 11578), (131072, 11580), (256, 11582), (10240, 11584), (665600, 11586), (534784, 11588), (534528, 11590), (141568, 11592), (141312, 11594), (10496, 11596), (8208, 11598), (663568, 11600), (532752, 11602), (532496, 11604), (139536, 11606), (139280, 11608), (8464, 11610), (8192, 11612), (663552, 11614), (532736, 11616), (532480, 11618), (139520, 11620), (139264, 11622), (8448, 11624), (2064, 11626), (657424, 11628), (526608, 11630), (526352, 11632), (133392, 11634), (133136, 11636), (2320, 11638), (2048, 11640), (657408, 11642), (526592, 11644), (526336, 11646), (133376, 11648), (133120, 11650), (2304, 11652), (16, 11654), (655376, 11656), (524560, 11658), (524304, 11660), (131344, 11662), (131088, 11664), (272, 11666)]
    (RawFast.sound_cons (P := P) aux11570.mpr (RawFast.sound_cons (P := P) aux11572.mpr (RawFast.sound_cons (P := P) aux11574.mpr (RawFast.sound_cons (P := P) aux11576.mpr (RawFast.sound_cons (P := P) aux11578.mpr (RawFast.sound_cons (P := P) aux11580.mpr (RawFast.sound_cons (P := P) aux11582.mpr (RawFast.sound_cons (P := P) aux11584.mpr (RawFast.sound_cons (P := P) aux11586.mpr (RawFast.sound_cons (P := P) aux11588.mpr (RawFast.sound_cons (P := P) aux11590.mpr (RawFast.sound_cons (P := P) aux11592.mpr (RawFast.sound_cons (P := P) aux11594.mpr (RawFast.sound_cons (P := P) aux11596.mpr (RawFast.sound_cons (P := P) aux11598.mpr (RawFast.sound_cons (P := P) aux11600.mpr (RawFast.sound_cons (P := P) aux11602.mpr (RawFast.sound_cons (P := P) aux11604.mpr (RawFast.sound_cons (P := P) aux11606.mpr (RawFast.sound_cons (P := P) aux11608.mpr (RawFast.sound_cons (P := P) aux11610.mpr (RawFast.sound_cons (P := P) aux11612.mpr (RawFast.sound_cons (P := P) aux11614.mpr (RawFast.sound_cons (P := P) aux11616.mpr (RawFast.sound_cons (P := P) aux11618.mpr (RawFast.sound_cons (P := P) aux11620.mpr (RawFast.sound_cons (P := P) aux11622.mpr (RawFast.sound_cons (P := P) aux11624.mpr (RawFast.sound_cons (P := P) aux11626.mpr (RawFast.sound_cons (P := P) aux11628.mpr (RawFast.sound_cons (P := P) aux11630.mpr (RawFast.sound_cons (P := P) aux11632.mpr (RawFast.sound_cons (P := P) aux11634.mpr (RawFast.sound_cons (P := P) aux11636.mpr (RawFast.sound_cons (P := P) aux11638.mpr (RawFast.sound_cons (P := P) aux11640.mpr (RawFast.sound_cons (P := P) aux11642.mpr (RawFast.sound_cons (P := P) aux11644.mpr (RawFast.sound_cons (P := P) aux11646.mpr (RawFast.sound_cons (P := P) aux11648.mpr (RawFast.sound_cons (P := P) aux11650.mpr (RawFast.sound_cons (P := P) aux11652.mpr (RawFast.sound_cons (P := P) aux11654.mpr (RawFast.sound_cons (P := P) aux11656.mpr (RawFast.sound_cons (P := P) aux11658.mpr (RawFast.sound_cons (P := P) aux11660.mpr (RawFast.sound_cons (P := P) aux11662.mpr (RawFast.sound_cons (P := P) aux11664.mpr (RawFast.sound_cons (P := P) aux11666.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [11570, 11572, 11574, 11576, 11578, 11580, 11582, 11584, 11586, 11588, 11590, 11592, 11594, 11596, 11598, 11600, 11602, 11604, 11606, 11608, 11610, 11612, 11614, 11616, 11618, 11620, 11622, 11624, 11626, 11628, 11630, 11632, 11634, 11636, 11638, 11640, 11642, 11644, 11646, 11648, 11650, 11652, 11654, 11656, 11658, 11660, 11662, 11664, 11666] (by decide +kernel)

private theorem c53795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11955 → ¬ v t A B 42 → False := by
  intro p deny
  have hsw := (aux11955.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 41 42 [0, 1, 2, 1, 2, 1, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11956 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11956.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11957 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11957.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11958 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11958.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11959 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11959.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11960 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11960.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11961 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux11961.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11962 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11962.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11963 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux11963.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11964 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux11964.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11965 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux11965.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11966 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux11966.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11967 → ¬ v t A B 42 → False := by
  intro p deny
  have hsw := (aux11967.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 41 42 [0, 1, 2, 1, 2, 1, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11968 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11968.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11969 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux11969.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11970 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11970.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11971 → ¬ v t A B 11271 → False := by
  intro p deny
  exact deny (aux11271.mpr (aux11971.mp p).2)

private theorem c53900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11972 → ¬ v t A B 11273 → False := by
  intro p deny
  exact deny (aux11273.mpr (aux11972.mp p).2)

private theorem c53901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11973 → ¬ v t A B 11291 → False := by
  intro p deny
  exact deny (aux11291.mpr (aux11973.mp p).2)

private theorem c53902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11974 → ¬ v t A B 11293 → False := by
  intro p deny
  exact deny (aux11293.mpr (aux11974.mp p).2)

private theorem c53904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11975 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux11975.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11976 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11976.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11977 → ¬ v t A B 11325 → False := by
  intro p deny
  exact deny (aux11325.mpr (aux11977.mp p).2)

private theorem c53908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11978 → ¬ v t A B 11327 → False := by
  intro p deny
  exact deny (aux11327.mpr (aux11978.mp p).2)

private theorem c53910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11979 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux11979.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11980 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux11980.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11981 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11981.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11982 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11982.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11983 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux11983.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11984 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11984.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11985 → ¬ v t A B 11275 → False := by
  intro p deny
  exact deny (aux11275.mpr (aux11985.mp p).2)

private theorem c53926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11986 → ¬ v t A B 11277 → False := by
  intro p deny
  exact deny (aux11277.mpr (aux11986.mp p).2)

private theorem c53927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11987 → ¬ v t A B 11295 → False := by
  intro p deny
  exact deny (aux11295.mpr (aux11987.mp p).2)

private theorem c53928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11988 → ¬ v t A B 11297 → False := by
  intro p deny
  exact deny (aux11297.mpr (aux11988.mp p).2)

private theorem c53930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11989 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux11989.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11990 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11990.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11991 → ¬ v t A B 11329 → False := by
  intro p deny
  exact deny (aux11329.mpr (aux11991.mp p).2)

private theorem c53934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11992 → ¬ v t A B 11331 → False := by
  intro p deny
  exact deny (aux11331.mpr (aux11992.mp p).2)

private theorem c53936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11993 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux11993.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11994 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux11994.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11995 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux11995.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11996 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux11996.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11997 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux11997.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 11998 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux11998.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 11999 → ¬ v t A B 9857 → False := by
  intro p deny
  exact deny (aux9857.mpr (aux11999.mp p).2)

private theorem c53961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12000 → ¬ v t A B 9859 → False := by
  intro p deny
  exact deny (aux9859.mpr (aux12000.mp p).2)

private theorem c53963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12001 → ¬ v t A B 9873 → False := by
  intro p deny
  exact deny (aux9873.mpr (aux12001.mp p).2)

private theorem c53965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12002 → ¬ v t A B 9875 → False := by
  intro p deny
  exact deny (aux9875.mpr (aux12002.mp p).2)

private theorem c53970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12003 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux12003.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12004 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12004.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12005 → ¬ v t A B 9897 → False := by
  intro p deny
  exact deny (aux9897.mpr (aux12005.mp p).2)

private theorem c53977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12006 → ¬ v t A B 9899 → False := by
  intro p deny
  exact deny (aux9899.mpr (aux12006.mp p).2)

private theorem c53982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12007 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux12007.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12008 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux12008.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12009 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux12009.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12010 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux12010.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c53997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12011 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux12011.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12012 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12012.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12013 → ¬ v t A B 11281 → False := by
  intro p deny
  exact deny (aux11281.mpr (aux12013.mp p).2)

private theorem c54004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12014 → ¬ v t A B 11283 → False := by
  intro p deny
  exact deny (aux11283.mpr (aux12014.mp p).2)

private theorem c54005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12015 → ¬ v t A B 11301 → False := by
  intro p deny
  exact deny (aux11301.mpr (aux12015.mp p).2)

private theorem c54006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12016 → ¬ v t A B 11303 → False := by
  intro p deny
  exact deny (aux11303.mpr (aux12016.mp p).2)

private theorem c54008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12017 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux12017.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12018 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12018.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12019 → ¬ v t A B 11335 → False := by
  intro p deny
  exact deny (aux11335.mpr (aux12019.mp p).2)

private theorem c54012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12020 → ¬ v t A B 11337 → False := by
  intro p deny
  exact deny (aux11337.mpr (aux12020.mp p).2)

private theorem c54014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12021 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux12021.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12022 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux12022.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12023 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux12023.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12024 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux12024.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12025 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux12025.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12026 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12026.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12027 → ¬ v t A B 9935 → False := by
  intro p deny
  exact deny (aux9935.mpr (aux12027.mp p).2)

private theorem c54039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12028 → ¬ v t A B 9937 → False := by
  intro p deny
  exact deny (aux9937.mpr (aux12028.mp p).2)

private theorem c54041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12029 → ¬ v t A B 9941 → False := by
  intro p deny
  exact deny (aux9941.mpr (aux12029.mp p).2)

private theorem c54043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12030 → ¬ v t A B 9943 → False := by
  intro p deny
  exact deny (aux9943.mpr (aux12030.mp p).2)

private theorem c54048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12031 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux12031.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12032 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12032.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12033 → ¬ v t A B 9951 → False := by
  intro p deny
  exact deny (aux9951.mpr (aux12033.mp p).2)

private theorem c54055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 12034 → ¬ v t A B 9953 → False := by
  intro p deny
  exact deny (aux9953.mpr (aux12034.mp p).2)

private theorem c54060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12035 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux12035.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12036 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux12036.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12037 → ¬ v t A B 41 → False := by
  intro p deny
  have hsw := (aux12037.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 40 41 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12038 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux12038.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12039 → ¬ v t A B 42 → False := by
  intro p deny
  have hsw := (aux12039.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 41 42 [0, 1, 2, 1, 2, 1, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12040 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12040.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12041 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux12041.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12042 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux12042.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12043 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux12043.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12044 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux12044.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12045 → ¬ v t A B 66 → False := by
  intro p deny
  have hsw := (aux12045.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 65 66 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12046 → ¬ v t A B 157 → False := by
  intro p deny
  have hsw := (aux12046.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 65 157 [0, 1, 2, 3, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12047 → ¬ v t A B 45 → False := by
  intro p deny
  have hsw := (aux12047.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 44 45 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12048 → ¬ v t A B 136 → False := by
  intro p deny
  have hsw := (aux12048.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 44 136 [0, 1, 2, 1, 2, 3, 4] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12049 → ¬ v t A B 69 → False := by
  intro p deny
  have hsw := (aux12049.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 68 69 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12050 → ¬ v t A B 160 → False := by
  intro p deny
  have hsw := (aux12050.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 68 160 [0, 1, 2, 3, 2, 3, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => false | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12051 → ¬ v t A B 42 → False := by
  intro p deny
  have hsw := (aux12051.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) false 41 42 [0, 1, 2, 1, 2, 1, 3] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => true) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 12052 → ¬ v t A B 132 → False := by
  intro p deny
  have hsw := (aux12052.mp p).1 (fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false)
    (PairedIndex.respects_of_bit h.agree _ _ (by decide +kernel))
    (PairedIndex.flat_of_bit _ (by decide +kernel))
  have h1 := (litPatEq (t := t) (A := A) (B := B) true 40 132 [0, 1, 2, 1, 2, 1, 2] (fun i => Paired.flip pair_1 ((fun (i : Fin 7) => match i.val with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => true | _ => false) i) (IndexBasic.read [0, 1, 2, 1, 2, 3, 2] i)) (by decide) rfl rfl (by decide +kernel))
  exact deny (h1.mpr hsw)

private theorem c54125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 43 → ¬ v t A B 11955 → ¬ v t A B 11957 → ¬ v t A B 11959 → ¬ v t A B 11961 → ¬ v t A B 11963 → ¬ v t A B 11965 → ¬ v t A B 11967 → ¬ v t A B 11969 → ¬ v t A B 11971 → ¬ v t A B 11973 → ¬ v t A B 11975 → ¬ v t A B 11977 → ¬ v t A B 11979 → ¬ v t A B 11981 → ¬ v t A B 11983 → ¬ v t A B 11985 → ¬ v t A B 11987 → ¬ v t A B 11989 → ¬ v t A B 11991 → ¬ v t A B 11993 → ¬ v t A B 11995 → ¬ v t A B 11997 → ¬ v t A B 11999 → ¬ v t A B 12001 → ¬ v t A B 12003 → ¬ v t A B 12005 → ¬ v t A B 12007 → ¬ v t A B 12009 → ¬ v t A B 12011 → ¬ v t A B 12013 → ¬ v t A B 12015 → ¬ v t A B 12017 → ¬ v t A B 12019 → ¬ v t A B 12021 → ¬ v t A B 12023 → ¬ v t A B 12025 → ¬ v t A B 12027 → ¬ v t A B 12029 → ¬ v t A B 12031 → ¬ v t A B 12033 → ¬ v t A B 12035 → ¬ v t A B 12037 → ¬ v t A B 12039 → ¬ v t A B 12041 → ¬ v t A B 12043 → ¬ v t A B 12045 → ¬ v t A B 12047 → ¬ v t A B 12049 → ¬ v t A B 12051 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t A (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t B (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.sep h.cut h.ha h.hb
    ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 2, 1, 2, 3, 2] (blocks (IndexBasic.read [0, 1, 2, 1, 2, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 11955), (10240, 11957), (8208, 11959), (8192, 11961), (2064, 11963), (2048, 11965), (16, 11967), (655360, 11969), (665600, 11971), (663568, 11973), (663552, 11975), (657424, 11977), (657408, 11979), (655376, 11981), (524544, 11983), (534784, 11985), (532752, 11987), (532736, 11989), (526608, 11991), (526592, 11993), (524560, 11995), (524288, 11997), (534528, 11999), (532496, 12001), (532480, 12003), (526352, 12005), (526336, 12007), (524304, 12009), (131328, 12011), (141568, 12013), (139536, 12015), (139520, 12017), (133392, 12019), (133376, 12021), (131344, 12023), (131072, 12025), (141312, 12027), (139280, 12029), (139264, 12031), (133136, 12033), (133120, 12035), (131088, 12037), (256, 12039), (10496, 12041), (8464, 12043), (8448, 12045), (2320, 12047), (2304, 12049), (272, 12051)]
    (RawFast.sound_cons (P := P) aux11955.mpr (RawFast.sound_cons (P := P) aux11957.mpr (RawFast.sound_cons (P := P) aux11959.mpr (RawFast.sound_cons (P := P) aux11961.mpr (RawFast.sound_cons (P := P) aux11963.mpr (RawFast.sound_cons (P := P) aux11965.mpr (RawFast.sound_cons (P := P) aux11967.mpr (RawFast.sound_cons (P := P) aux11969.mpr (RawFast.sound_cons (P := P) aux11971.mpr (RawFast.sound_cons (P := P) aux11973.mpr (RawFast.sound_cons (P := P) aux11975.mpr (RawFast.sound_cons (P := P) aux11977.mpr (RawFast.sound_cons (P := P) aux11979.mpr (RawFast.sound_cons (P := P) aux11981.mpr (RawFast.sound_cons (P := P) aux11983.mpr (RawFast.sound_cons (P := P) aux11985.mpr (RawFast.sound_cons (P := P) aux11987.mpr (RawFast.sound_cons (P := P) aux11989.mpr (RawFast.sound_cons (P := P) aux11991.mpr (RawFast.sound_cons (P := P) aux11993.mpr (RawFast.sound_cons (P := P) aux11995.mpr (RawFast.sound_cons (P := P) aux11997.mpr (RawFast.sound_cons (P := P) aux11999.mpr (RawFast.sound_cons (P := P) aux12001.mpr (RawFast.sound_cons (P := P) aux12003.mpr (RawFast.sound_cons (P := P) aux12005.mpr (RawFast.sound_cons (P := P) aux12007.mpr (RawFast.sound_cons (P := P) aux12009.mpr (RawFast.sound_cons (P := P) aux12011.mpr (RawFast.sound_cons (P := P) aux12013.mpr (RawFast.sound_cons (P := P) aux12015.mpr (RawFast.sound_cons (P := P) aux12017.mpr (RawFast.sound_cons (P := P) aux12019.mpr (RawFast.sound_cons (P := P) aux12021.mpr (RawFast.sound_cons (P := P) aux12023.mpr (RawFast.sound_cons (P := P) aux12025.mpr (RawFast.sound_cons (P := P) aux12027.mpr (RawFast.sound_cons (P := P) aux12029.mpr (RawFast.sound_cons (P := P) aux12031.mpr (RawFast.sound_cons (P := P) aux12033.mpr (RawFast.sound_cons (P := P) aux12035.mpr (RawFast.sound_cons (P := P) aux12037.mpr (RawFast.sound_cons (P := P) aux12039.mpr (RawFast.sound_cons (P := P) aux12041.mpr (RawFast.sound_cons (P := P) aux12043.mpr (RawFast.sound_cons (P := P) aux12045.mpr (RawFast.sound_cons (P := P) aux12047.mpr (RawFast.sound_cons (P := P) aux12049.mpr (RawFast.sound_cons (P := P) aux12051.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [11955, 11957, 11959, 11961, 11963, 11965, 11967, 11969, 11971, 11973, 11975, 11977, 11979, 11981, 11983, 11985, 11987, 11989, 11991, 11993, 11995, 11997, 11999, 12001, 12003, 12005, 12007, 12009, 12011, 12013, 12015, 12017, 12019, 12021, 12023, 12025, 12027, 12029, 12031, 12033, 12035, 12037, 12039, 12041, 12043, 12045, 12047, 12049, 12051] (by decide +kernel)

private theorem c54126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 104099) : v t A B 134 → ¬ v t A B 11956 → ¬ v t A B 11958 → ¬ v t A B 11960 → ¬ v t A B 11962 → ¬ v t A B 11964 → ¬ v t A B 11966 → ¬ v t A B 11968 → ¬ v t A B 11970 → ¬ v t A B 11972 → ¬ v t A B 11974 → ¬ v t A B 11976 → ¬ v t A B 11978 → ¬ v t A B 11980 → ¬ v t A B 11982 → ¬ v t A B 11984 → ¬ v t A B 11986 → ¬ v t A B 11988 → ¬ v t A B 11990 → ¬ v t A B 11992 → ¬ v t A B 11994 → ¬ v t A B 11996 → ¬ v t A B 11998 → ¬ v t A B 12000 → ¬ v t A B 12002 → ¬ v t A B 12004 → ¬ v t A B 12006 → ¬ v t A B 12008 → ¬ v t A B 12010 → ¬ v t A B 12012 → ¬ v t A B 12014 → ¬ v t A B 12016 → ¬ v t A B 12018 → ¬ v t A B 12020 → ¬ v t A B 12022 → ¬ v t A B 12024 → ¬ v t A B 12026 → ¬ v t A B 12028 → ¬ v t A B 12030 → ¬ v t A B 12032 → ¬ v t A B 12034 → ¬ v t A B 12036 → ¬ v t A B 12038 → ¬ v t A B 12040 → ¬ v t A B 12042 → ¬ v t A B 12044 → ¬ v t A B 12046 → ¬ v t A B 12048 → ¬ v t A B 12050 → ¬ v t A B 12052 → False := by
  intro p
  let P : Nat → Prop := fun e =>
    Paired.Switches G t B (IndexBasic.read [0, 1, 2, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet e) ∧
    Paired.Projects G t A (PairedIndex.edgeSet e)
  exact RawFast.positive_of_forest h.agree h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb
    ((litPat (t := t) (A := A) (B := B) true 42 134 [0, 1, 2, 1, 2, 3, 2] (blocks (IndexBasic.read [0, 1, 2, 1, 2, 3, 2])) (by decide) rfl rfl rfl).mp p)
    [(0, 11956), (10240, 11958), (8208, 11960), (8192, 11962), (2064, 11964), (2048, 11966), (16, 11968), (655360, 11970), (665600, 11972), (663568, 11974), (663552, 11976), (657424, 11978), (657408, 11980), (655376, 11982), (524544, 11984), (534784, 11986), (532752, 11988), (532736, 11990), (526608, 11992), (526592, 11994), (524560, 11996), (524288, 11998), (534528, 12000), (532496, 12002), (532480, 12004), (526352, 12006), (526336, 12008), (524304, 12010), (131328, 12012), (141568, 12014), (139536, 12016), (139520, 12018), (133392, 12020), (133376, 12022), (131344, 12024), (131072, 12026), (141312, 12028), (139280, 12030), (139264, 12032), (133136, 12034), (133120, 12036), (131088, 12038), (256, 12040), (10496, 12042), (8464, 12044), (8448, 12046), (2320, 12048), (2304, 12050), (272, 12052)]
    (RawFast.sound_cons (P := P) aux11956.mpr (RawFast.sound_cons (P := P) aux11958.mpr (RawFast.sound_cons (P := P) aux11960.mpr (RawFast.sound_cons (P := P) aux11962.mpr (RawFast.sound_cons (P := P) aux11964.mpr (RawFast.sound_cons (P := P) aux11966.mpr (RawFast.sound_cons (P := P) aux11968.mpr (RawFast.sound_cons (P := P) aux11970.mpr (RawFast.sound_cons (P := P) aux11972.mpr (RawFast.sound_cons (P := P) aux11974.mpr (RawFast.sound_cons (P := P) aux11976.mpr (RawFast.sound_cons (P := P) aux11978.mpr (RawFast.sound_cons (P := P) aux11980.mpr (RawFast.sound_cons (P := P) aux11982.mpr (RawFast.sound_cons (P := P) aux11984.mpr (RawFast.sound_cons (P := P) aux11986.mpr (RawFast.sound_cons (P := P) aux11988.mpr (RawFast.sound_cons (P := P) aux11990.mpr (RawFast.sound_cons (P := P) aux11992.mpr (RawFast.sound_cons (P := P) aux11994.mpr (RawFast.sound_cons (P := P) aux11996.mpr (RawFast.sound_cons (P := P) aux11998.mpr (RawFast.sound_cons (P := P) aux12000.mpr (RawFast.sound_cons (P := P) aux12002.mpr (RawFast.sound_cons (P := P) aux12004.mpr (RawFast.sound_cons (P := P) aux12006.mpr (RawFast.sound_cons (P := P) aux12008.mpr (RawFast.sound_cons (P := P) aux12010.mpr (RawFast.sound_cons (P := P) aux12012.mpr (RawFast.sound_cons (P := P) aux12014.mpr (RawFast.sound_cons (P := P) aux12016.mpr (RawFast.sound_cons (P := P) aux12018.mpr (RawFast.sound_cons (P := P) aux12020.mpr (RawFast.sound_cons (P := P) aux12022.mpr (RawFast.sound_cons (P := P) aux12024.mpr (RawFast.sound_cons (P := P) aux12026.mpr (RawFast.sound_cons (P := P) aux12028.mpr (RawFast.sound_cons (P := P) aux12030.mpr (RawFast.sound_cons (P := P) aux12032.mpr (RawFast.sound_cons (P := P) aux12034.mpr (RawFast.sound_cons (P := P) aux12036.mpr (RawFast.sound_cons (P := P) aux12038.mpr (RawFast.sound_cons (P := P) aux12040.mpr (RawFast.sound_cons (P := P) aux12042.mpr (RawFast.sound_cons (P := P) aux12044.mpr (RawFast.sound_cons (P := P) aux12046.mpr (RawFast.sound_cons (P := P) aux12048.mpr (RawFast.sound_cons (P := P) aux12050.mpr (RawFast.sound_cons (P := P) aux12052.mpr (RawFast.sound_nil (P := P)))))))))))))))))))))))))))))))))))))))))))))))))))
    [11956, 11958, 11960, 11962, 11964, 11966, 11968, 11970, 11972, 11974, 11976, 11978, 11980, 11982, 11984, 11986, 11988, 11990, 11992, 11994, 11996, 11998, 12000, 12002, 12004, 12006, 12008, 12010, 12012, 12014, 12016, 12018, 12020, 12022, 12024, 12026, 12028, 12030, 12032, 12034, 12036, 12038, 12040, 12042, 12044, 12046, 12048, 12050, 12052] (by decide +kernel)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 104099 i j = true) : False := by
  have agree : Realizes G t 104099 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 104099 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R104099.unsat (v t A B) (show R104099.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c22 h, c46 h⟩, ⟨no 5 (by decide), no 10 (by decide)⟩⟩, ⟨⟨no 14 (by decide), no 29 (by decide)⟩, ⟨no 41 (by decide), no 42 (by decide)⟩⟩⟩, ⟨⟨⟨no 43 (by decide), no 44 (by decide)⟩, ⟨no 45 (by decide), no 46 (by decide)⟩⟩, ⟨⟨no 49 (by decide), no 59 (by decide)⟩, ⟨no 65 (by decide), no 68 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 69 (by decide), no 80 (by decide)⟩, ⟨no 85 (by decide), row451 h.agree (rest t A B)⟩⟩, ⟨⟨row452 h.agree (rest t A B), row455 h.agree (rest t A B)⟩, ⟨row456 h.agree (rest t A B), row457 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row458 h.agree (rest t A B), row465 h.agree (rest t A B)⟩, ⟨row541 h.agree (rest t A B), row542 h.agree (rest t A B)⟩⟩, ⟨⟨row549 h.agree (rest t A B), row550 h.agree (rest t A B)⟩, ⟨row557 h.agree (rest t A B), row558 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row630 h.agree (rest t A B), row633 h.agree (rest t A B)⟩, ⟨row635 h.agree (rest t A B), row636 h.agree (rest t A B)⟩⟩, ⟨⟨row648 h.agree (rest t A B), row655 h.agree (rest t A B)⟩, ⟨row743 h.agree (rest t A B), row744 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row745 h.agree (rest t A B), row746 h.agree (rest t A B)⟩, ⟨row751 h.agree (rest t A B), row752 h.agree (rest t A B)⟩⟩, ⟨⟨row759 h.agree (rest t A B), row760 h.agree (rest t A B)⟩, ⟨row913 h.agree (rest t A B), row915 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row916 h.agree (rest t A B), row918 h.agree (rest t A B)⟩, ⟨row919 h.agree (rest t A B), row920 h.agree (rest t A B)⟩⟩, ⟨⟨row929 h.agree (rest t A B), row956 h.agree (rest t A B)⟩, ⟨row1023 h.agree (rest t A B), row1025 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1026 h.agree (rest t A B), row1046 h.agree (rest t A B)⟩, ⟨row1047 h.agree (rest t A B), row1048 h.agree (rest t A B)⟩⟩, ⟨⟨row1123 h.agree (rest t A B), row1124 h.agree (rest t A B)⟩, ⟨row1131 h.agree (rest t A B), row1132 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1137 h.agree (rest t A B), row1199 h.agree (rest t A B)⟩, ⟨row1200 h.agree (rest t A B), row1205 h.agree (rest t A B)⟩⟩, ⟨⟨row1211 h.agree (rest t A B), row1212 h.agree (rest t A B)⟩, ⟨row1235 h.agree (rest t A B), row1309 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row1310 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row1311 h.agree (rest t A B)⟩, ⟨row1312 h.agree (rest t A B), row1313 h.agree (rest t A B)⟩⟩, ⟨⟨row1314 h.agree (rest t A B), row1315 h.agree (rest t A B)⟩, ⟨row1316 h.agree (rest t A B), row1317 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1318 h.agree (rest t A B), row1325 h.agree (rest t A B)⟩, ⟨row1409 h.agree (rest t A B), row1410 h.agree (rest t A B)⟩⟩, ⟨⟨row1416 h.agree (rest t A B), row1423 h.agree (rest t A B)⟩, ⟨row1424 h.agree (rest t A B), row1440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1517 h.agree (rest t A B), row1518 h.agree (rest t A B)⟩, ⟨row1521 h.agree (rest t A B), row1522 h.agree (rest t A B)⟩⟩, ⟨⟨row1532 h.agree (rest t A B), row1603 h.agree (rest t A B)⟩, ⟨row1604 h.agree (rest t A B), row1605 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1606 h.agree (rest t A B), row1608 h.agree (rest t A B)⟩, ⟨row1618 h.agree (rest t A B), row1622 h.agree (rest t A B)⟩⟩, ⟨⟨row1650 h.agree (rest t A B), row1773 h.agree (rest t A B)⟩, ⟨row1774 h.agree (rest t A B), row1775 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1776 h.agree (rest t A B), row1780 h.agree (rest t A B)⟩, ⟨row1878 h.agree (rest t A B), row1885 h.agree (rest t A B)⟩⟩, ⟨⟨row1886 h.agree (rest t A B), row1894 h.agree (rest t A B)⟩, ⟨row1961 h.agree (rest t A B), row1962 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1968 h.agree (rest t A B), row1974 h.agree (rest t A B)⟩, ⟨row1977 h.agree (rest t A B), row1978 h.agree (rest t A B)⟩⟩, ⟨⟨row2030 h.agree (rest t A B), row2059 h.agree (rest t A B)⟩, ⟨row2060 h.agree (rest t A B), row2061 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2062 h.agree (rest t A B), row2065 h.agree (rest t A B)⟩, ⟨row2066 h.agree (rest t A B), row2068 h.agree (rest t A B)⟩⟩, ⟨⟨row2073 h.agree (rest t A B), row2074 h.agree (rest t A B)⟩, ⟨row2169 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2170 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2171 h.agree (rest t A B), row2172 h.agree (rest t A B)⟩, ⟨row2271 h.agree (rest t A B), row2272 h.agree (rest t A B)⟩⟩, ⟨⟨row2403 h.agree (rest t A B), row2404 h.agree (rest t A B)⟩, ⟨row2521 h.agree (rest t A B), row2522 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2655 h.agree (rest t A B), row2656 h.agree (rest t A B)⟩, ⟨row2747 h.agree (rest t A B), row2750 h.agree (rest t A B)⟩⟩, ⟨⟨row2761 h.agree (rest t A B), row2762 h.agree (rest t A B)⟩, ⟨row2877 h.agree (rest t A B), row2878 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2943 h.agree (rest t A B), row2944 h.agree (rest t A B)⟩, ⟨row3013 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3014 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3015 h.agree (rest t A B), row3016 h.agree (rest t A B)⟩, ⟨row3101 h.agree (rest t A B), row3115 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3116 h.agree (rest t A B), row3244 h.agree (rest t A B)⟩, ⟨row3251 h.agree (rest t A B), row3275 h.agree (rest t A B)⟩⟩, ⟨⟨row3276 h.agree (rest t A B), row3365 h.agree (rest t A B)⟩, ⟨row3366 h.agree (rest t A B), row3367 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3368 h.agree (rest t A B), row3377 h.agree (rest t A B)⟩, ⟨row3381 h.agree (rest t A B), row3382 h.agree (rest t A B)⟩⟩, ⟨⟨row3481 h.agree (rest t A B), row3482 h.agree (rest t A B)⟩, ⟨row3485 h.agree (rest t A B), row3486 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3495 h.agree (rest t A B), row3572 h.agree (rest t A B)⟩, ⟨row3579 h.agree (rest t A B), row3593 h.agree (rest t A B)⟩⟩, ⟨⟨row3594 h.agree (rest t A B), row3601 h.agree (rest t A B)⟩, ⟨row3707 h.agree (rest t A B), row3721 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3722 h.agree (rest t A B), row3787 h.agree (rest t A B)⟩, ⟨row3788 h.agree (rest t A B), row3857 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row3858 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row4624 h.agree (rest t A B)⟩, ⟨row4629 h.agree (rest t A B), row4637 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4643 h.agree (rest t A B), row4715 h.agree (rest t A B)⟩, ⟨row4716 h.agree (rest t A B), row4721 h.agree (rest t A B)⟩⟩, ⟨⟨row4819 h.agree (rest t A B), row4820 h.agree (rest t A B)⟩, ⟨row4897 h.agree (rest t A B), row4899 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4900 h.agree (rest t A B), row4907 h.agree (rest t A B)⟩, ⟨row4913 h.agree (rest t A B), row5007 h.agree (rest t A B)⟩⟩, ⟨⟨row5009 h.agree (rest t A B), row5010 h.agree (rest t A B)⟩, ⟨row5035 h.agree (rest t A B), row5137 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5138 h.agree (rest t A B), row5271 h.agree (rest t A B)⟩, ⟨row5276 h.agree (rest t A B), row5277 h.agree (rest t A B)⟩⟩, ⟨⟨row5367 h.agree (rest t A B), row5375 h.agree (rest t A B)⟩, ⟨row5384 h.agree (rest t A B), row5385 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5471 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5472 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row11925 h.agree (rest t A B), row11926 h.agree (rest t A B)⟩⟩, ⟨⟨row12015 h.agree (rest t A B), row12016 h.agree (rest t A B)⟩, ⟨row12121 h.agree (rest t A B), row12122 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12201 h.agree (rest t A B), row12202 h.agree (rest t A B)⟩, ⟨row12309 h.agree (rest t A B), row12310 h.agree (rest t A B)⟩⟩, ⟨⟨row12431 h.agree (rest t A B), row12432 h.agree (rest t A B)⟩, ⟨row12571 h.agree (rest t A B), row12572 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12663 h.agree (rest t A B), row12664 h.agree (rest t A B)⟩, ⟨row12773 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12774 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13580 h.agree (rest t A B), row13582 h.agree (rest t A B)⟩, ⟨row13594 h.agree (rest t A B), row13602 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13676 h.agree (rest t A B), row13688 h.agree (rest t A B)⟩, ⟨row13764 h.agree (rest t A B), row13766 h.agree (rest t A B)⟩⟩, ⟨⟨row13782 h.agree (rest t A B), row13878 h.agree (rest t A B)⟩, ⟨row13962 h.agree (rest t A B), row14102 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14108 h.agree (rest t A B), row14126 h.agree (rest t A B)⟩, ⟨row14242 h.agree (rest t A B), row14256 h.agree (rest t A B)⟩⟩, ⟨⟨row14358 h.agree (rest t A B), row14360 h.agree (rest t A B)⟩, ⟨row14372 h.agree (rest t A B), row14380 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14426 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, c22340 h⟩, ⟨c22344 h, c22347 h⟩⟩, ⟨⟨c22348 h, c22350 h⟩, ⟨c22351 h, c22352 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c22354 h, c22355 h⟩, ⟨c22357 h, c22359 h⟩⟩, ⟨⟨c22361 h, c22363⟩, ⟨c22364, c22366⟩⟩⟩, ⟨⟨⟨c22368, c22372 h⟩, ⟨c22373 h, c22374⟩⟩, ⟨⟨c22383 h, c22385⟩, ⟨c22394 h, c22396⟩⟩⟩⟩, ⟨⟨⟨⟨c22397, c22401⟩, ⟨c22405 h, c36334 h⟩⟩, ⟨⟨c36343 h, c36400 h⟩, ⟨c36409 h, c36486 h⟩⟩⟩, ⟨⟨⟨c36495 h, c36718 h⟩, ⟨c36728 h, c36738 h⟩⟩, ⟨⟨c36748 h, c36766 h⟩, ⟨c36776 h, c47774 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c47783 h, c47840 h⟩, ⟨c47849 h, c47926 h⟩⟩, ⟨⟨c47935 h, c48086 h⟩, ⟨c48096 h, c48114 h⟩⟩⟩, ⟨⟨⟨c48124 h, c48166 h⟩, ⟨c48176 h, c51812 h⟩⟩, ⟨⟨c51818 h, c51829 h⟩, ⟨c51835 h, c51844 h⟩⟩⟩⟩, ⟨⟨⟨⟨c51852 h, c51861 h⟩, ⟨c51869 h, c51883 h⟩⟩, ⟨⟨c51890 h, c51900 h⟩, ⟨c51907 h, c51933 h⟩⟩⟩, ⟨⟨⟨c51940 h, c51949 h⟩, ⟨c51957 h, c51966 h⟩⟩, ⟨⟨c51967 h, c51983 h⟩, ⟨c51991 h, c52005 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c52006 h, c52023 h⟩, ⟨c52029 h, c52107 h⟩⟩, ⟨⟨c52114 h, c52124 h⟩, ⟨c52131 h, c52140 h⟩⟩⟩, ⟨⟨⟨c52148 h, c52157 h⟩, ⟨c52165 h, c52180 h⟩⟩, ⟨⟨c52186 h, c52197 h⟩, ⟨c52203 h, c52779 h⟩⟩⟩⟩, ⟨⟨⟨⟨c52803 h, c52807 h⟩, ⟨c52811 h, c52815 h⟩⟩, ⟨⟨c52819 h, c52824 h⟩, ⟨c52836 h, c52839 h⟩⟩⟩, ⟨⟨⟨c52843 h, c52849 h⟩, ⟨c52860 h, c52864 h⟩⟩, ⟨⟨c52876 h, c52878 h⟩, ⟨c52883 h, c52885⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c52886, c52887⟩, ⟨c52888, c52890 h⟩⟩, ⟨⟨c52892 h, c52893⟩, ⟨c52894, c52896 h⟩⟩⟩, ⟨⟨⟨c52898 h, c52900 h⟩, ⟨c52902 h, c52904 h⟩⟩, ⟨⟨c52909 h, c52911⟩, ⟨c52912, c52913⟩⟩⟩⟩, ⟨⟨⟨⟨c52914, c52916 h⟩, ⟨c52918 h, c52919⟩⟩, ⟨⟨c52920, c52922 h⟩, ⟨c52924 h, c52926 h⟩⟩⟩, ⟨⟨⟨c52928 h, c52934 h⟩, ⟨c52943 h, c52945⟩⟩, ⟨⟨c52947, c52949⟩, ⟨c52951, c52956 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c52960 h, c52961⟩, ⟨c52963, c52968 h⟩⟩, ⟨⟨c52972 h, c52976 h⟩, ⟨c52980 h, c52982 h⟩⟩⟩, ⟨⟨⟨c52987 h, c52989⟩, ⟨c52990, c52991⟩⟩, ⟨⟨c52992, c52994 h⟩, ⟨c52996 h, c52997⟩⟩⟩⟩, ⟨⟨⟨⟨c52998, c53000 h⟩, ⟨c53002 h, c53004 h⟩⟩, ⟨⟨c53006 h, c53012 h⟩, ⟨c53021 h, c53023⟩⟩⟩, ⟨⟨⟨c53025, c53027⟩, ⟨c53029, c53034 h⟩⟩, ⟨⟨c53038 h, c53039⟩, ⟨c53041, c53046 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c53050 h, c53054 h⟩, ⟨c53058 h, c53061 h⟩⟩, ⟨⟨c53073 h, c53076 h⟩, ⟨c53078 h, c53080 h⟩⟩⟩, ⟨⟨⟨c53082 h, c53084 h⟩, ⟨c53090 h, c53092 h⟩⟩, ⟨⟨c53094 h, c53097 h⟩, ⟨c53102 h, c53104 h⟩⟩⟩⟩, ⟨⟨⟨⟨c53110 h, c53111 h⟩, ⟨c53112 h, c53795 h⟩⟩, ⟨⟨c53817 h, c53821 h⟩, ⟨c53825 h, c53829 h⟩⟩⟩, ⟨⟨⟨c53833 h, c53842 h⟩, ⟨c53850 h, c53853 h⟩⟩, ⟨⟨c53857 h, c53866 h⟩, ⟨c53874 h, c53879 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c53890 h, c53893 h⟩, ⟨c53897 h, c53899⟩⟩, ⟨⟨c53900, c53901⟩, ⟨c53902, c53904 h⟩⟩⟩, ⟨⟨⟨c53906 h, c53907⟩, ⟨c53908, c53910 h⟩⟩, ⟨⟨c53912 h, c53914 h⟩, ⟨c53916 h, c53919 h⟩⟩⟩⟩, ⟨⟨⟨⟨c53923 h, c53925⟩, ⟨c53926, c53927⟩⟩, ⟨⟨c53928, c53930 h⟩, ⟨c53932 h, c53933⟩⟩⟩, ⟨⟨⟨c53934, c53936 h⟩, ⟨c53938 h, c53940 h⟩⟩, ⟨⟨c53942 h, c53949 h⟩, ⟨c53957 h, c53959⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c53961, c53963⟩, ⟨c53965, c53970 h⟩⟩, ⟨⟨c53974 h, c53975⟩, ⟨c53977, c53982 h⟩⟩⟩, ⟨⟨⟨c53986 h, c53990 h⟩, ⟨c53994 h, c53997 h⟩⟩, ⟨⟨c54001 h, c54003⟩, ⟨c54004, c54005⟩⟩⟩⟩, ⟨⟨⟨⟨c54006, c54008 h⟩, ⟨c54010 h, c54011⟩⟩, ⟨⟨c54012, c54014 h⟩, ⟨c54016 h, c54018 h⟩⟩⟩, ⟨⟨⟨c54020 h, c54027 h⟩, ⟨c54035 h, c54037⟩⟩, ⟨⟨c54039, c54041⟩, ⟨c54043, c54048 h⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c54052 h, c54053⟩, ⟨c54055, c54060 h⟩⟩, ⟨⟨c54064 h, c54068 h⟩, ⟨c54072 h, c54077 h⟩⟩⟩, ⟨⟨⟨c54087 h, c54090 h⟩, ⟨c54092 h, c54094 h⟩⟩, ⟨⟨c54096 h, c54100 h⟩, ⟨c54104 h, c54106 h⟩⟩⟩⟩, ⟨⟨⟨c54108 h, c54112 h⟩, ⟨c54116 h, c54119 h⟩⟩, ⟨⟨c54124 h, c54125 h⟩, c54126 h⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble104099
