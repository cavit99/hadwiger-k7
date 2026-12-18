import Section6Pilot.Rest102176
namespace Section6Pilot.Assemble102176
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask102176 Attach102176 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
theorem aux803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 803 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 803 (by decide)]
  rfl

theorem aux804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 804 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 804 (by decide)]
  rfl

theorem aux805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 805 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 805 (by decide)]
  rfl

theorem aux806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 806 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 806 (by decide)]
  rfl

theorem aux807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 807 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 807 (by decide)]
  rfl

theorem aux808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 808 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 808 (by decide)]
  rfl

theorem aux809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 809 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 809 (by decide)]
  rfl

theorem aux810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 810 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 810 (by decide)]
  rfl

theorem aux811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 811 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 811 (by decide)]
  rfl

theorem aux812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 812 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 812 (by decide)]
  rfl

theorem aux813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 813 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 813 (by decide)]
  rfl

theorem aux814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 814 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 814 (by decide)]
  rfl

theorem aux815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 815 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 815 (by decide)]
  rfl

theorem aux816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 816 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 816 (by decide)]
  rfl

theorem aux817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 817 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 817 (by decide)]
  rfl

theorem aux818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 818 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 818 (by decide)]
  rfl

theorem aux819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 819 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 819 (by decide)]
  rfl

theorem aux820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 820 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 820 (by decide)]
  rfl

theorem aux821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 821 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 821 (by decide)]
  rfl

theorem aux822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 822 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 822 (by decide)]
  rfl

theorem aux823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 823 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 823 (by decide)]
  rfl

theorem aux824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 824 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 824 (by decide)]
  rfl

theorem aux825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 825 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 825 (by decide)]
  rfl

theorem aux826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 826 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 826 (by decide)]
  rfl

theorem aux827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 827 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 827 (by decide)]
  rfl

theorem aux828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 828 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 828 (by decide)]
  rfl

theorem aux829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 829 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 829 (by decide)]
  rfl

theorem aux830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 830 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 830 (by decide)]
  rfl

theorem aux831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 831 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,2,5⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 831 (by decide)]
  rfl

theorem aux832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 832 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,2,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 832 (by decide)]
  rfl

theorem aux833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 833 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 833 (by decide)]
  rfl

theorem aux834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 834 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 834 (by decide)]
  rfl

theorem aux835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 835 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 835 (by decide)]
  rfl

theorem aux836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 836 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 836 (by decide)]
  rfl

theorem aux837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 837 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 837 (by decide)]
  rfl

theorem aux838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 838 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 838 (by decide)]
  rfl

theorem aux839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 839 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 839 (by decide)]
  rfl

theorem aux840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 840 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 840 (by decide)]
  rfl

theorem aux841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 841 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 841 (by decide)]
  rfl

theorem aux842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 842 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 842 (by decide)]
  rfl

theorem aux843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 843 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,6⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 843 (by decide)]
  rfl

theorem aux844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 844 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 844 (by decide)]
  rfl

theorem aux845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 845 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 845 (by decide)]
  rfl

theorem aux846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 846 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 846 (by decide)]
  rfl

theorem aux847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 847 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 847 (by decide)]
  rfl

theorem aux848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 848 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 848 (by decide)]
  rfl

theorem aux849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 849 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 849 (by decide)]
  rfl

theorem aux850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 850 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 850 (by decide)]
  rfl

theorem aux851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 851 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 851 (by decide)]
  rfl

theorem aux852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 852 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 852 (by decide)]
  rfl

theorem aux853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 853 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 853 (by decide)]
  rfl

theorem aux854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 854 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 854 (by decide)]
  rfl

theorem aux855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 855 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 855 (by decide)]
  rfl

theorem aux856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 856 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 856 (by decide)]
  rfl

theorem aux857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 857 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 857 (by decide)]
  rfl

theorem aux858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 858 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 858 (by decide)]
  rfl

theorem aux859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 859 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 859 (by decide)]
  rfl

theorem aux860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 860 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 860 (by decide)]
  rfl

theorem aux861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 861 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 861 (by decide)]
  rfl

theorem aux862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 862 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 862 (by decide)]
  rfl

theorem aux863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 863 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 863 (by decide)]
  rfl

theorem aux864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 864 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 864 (by decide)]
  rfl

theorem aux865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 865 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 865 (by decide)]
  rfl

theorem aux866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 866 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 866 (by decide)]
  rfl

theorem aux867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 867 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 867 (by decide)]
  rfl

theorem aux868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 868 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,2,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 868 (by decide)]
  rfl

theorem aux869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 869 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,5⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 869 (by decide)]
  rfl

theorem aux870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 870 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 870 (by decide)]
  rfl

theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,5⟩ 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,6⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,6⟩ 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,3,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,3,1⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,0⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,3,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,3,1⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,2,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

theorem aux886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 886 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,2,0⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 886 (by decide)]
  rfl

theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

theorem aux888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 888 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 888 (by decide)]
  rfl

theorem aux889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 889 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,1⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 889 (by decide)]
  rfl

theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,0⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

theorem aux894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 894 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 894 (by decide)]
  rfl

theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,1⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,0⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,1⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,3,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,3,0⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,2,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,2,1⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

theorem aux909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 909 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,3,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 909 (by decide)]
  rfl

theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,3,0⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

theorem aux911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 911 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 911 (by decide)]
  rfl

theorem aux912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 912 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 912 (by decide)]
  rfl

theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,1⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,0⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,1⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

theorem aux920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 920 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 920 (by decide)]
  rfl

theorem aux921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 921 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 921 (by decide)]
  rfl

theorem aux922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 922 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,0⟩ 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 922 (by decide)]
  rfl

theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

theorem aux924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 924 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 924 (by decide)]
  rfl

theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,1⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,0⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

theorem aux931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 931 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,1⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 931 (by decide)]
  rfl

theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,0⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,1⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

theorem aux938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 938 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 938 (by decide)]
  rfl

theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

theorem aux940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 940 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,0⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 940 (by decide)]
  rfl

theorem aux941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 941 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,1⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 941 (by decide)]
  rfl

theorem aux942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 942 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 942 (by decide)]
  rfl

theorem aux943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 943 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,1⟩ 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 943 (by decide)]
  rfl

theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,0⟩ := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,0⟩ 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,0⟩ 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ endFull t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

theorem aux948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 948 ↔ endC1 t B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 948 (by decide)]
  rfl

theorem aux949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 949 ↔ endC2 t A B {0,1,2} {3,5,6} 4 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 949 (by decide)]
  rfl

theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ endC2 t A B {0,1,2} {3,5,6} 4 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ endC2 t A B {0,1,2} {3,5,6} 4 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ endC3b t A B {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ ordFull t A {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ ordFull t A {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ endFull t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

theorem aux957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 957 ↔ endC1 t A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 957 (by decide)]
  rfl

theorem aux958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 958 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 958 (by decide)]
  rfl

theorem aux959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 959 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 959 (by decide)]
  rfl

theorem aux960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 960 ↔ endC2 t B A {0,1,2} {3,5,6} 4 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 960 (by decide)]
  rfl

theorem aux961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 961 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 961 (by decide)]
  rfl

theorem aux962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 962 ↔ endC3b t B A {0,1,2} {3,5,6} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 962 (by decide)]
  rfl

theorem aux963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 963 ↔ ordFull t B {0,1,2} {3,5,6} 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 963 (by decide)]
  rfl

theorem aux964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 964 ↔ ordFull t B {0,1,2} {3,5,6} 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 964 (by decide)]
  rfl

theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ ordFull t A {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

theorem aux966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 966 ↔ ordFull t A {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 966 (by decide)]
  rfl

theorem aux967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 967 ↔ endFull t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 967 (by decide)]
  rfl

theorem aux968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 968 ↔ endC1 t B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 968 (by decide)]
  rfl

theorem aux969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 969 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 969 (by decide)]
  rfl

theorem aux970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 970 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 970 (by decide)]
  rfl

theorem aux971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 971 ↔ endC2 t A B {3,5,6} {0,1,2} 4 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 971 (by decide)]
  rfl

theorem aux972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 972 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 972 (by decide)]
  rfl

theorem aux973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 973 ↔ endC3b t A B {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 973 (by decide)]
  rfl

theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ ordFull t B {3,5,6} {0,1,2} 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

theorem aux975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 975 ↔ ordFull t B {3,5,6} {0,1,2} 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 975 (by decide)]
  rfl

theorem aux976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 976 ↔ endFull t B A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 976 (by decide)]
  rfl

theorem aux977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 977 ↔ endC1 t A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 977 (by decide)]
  rfl

theorem aux978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 978 ↔ endC2 t B A {3,5,6} {0,1,2} 4 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 978 (by decide)]
  rfl

theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ endC2 t B A {3,5,6} {0,1,2} 4 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ endC2 t B A {3,5,6} {0,1,2} 4 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

theorem aux981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 981 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 981 (by decide)]
  rfl

theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ endC3b t B A {3,5,6} {0,1,2} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ endFull t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

theorem aux984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 984 ↔ endC1 t B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 984 (by decide)]
  rfl

theorem aux985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 985 ↔ endC2 t A B {0,1,2} {4,5,6} 3 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 985 (by decide)]
  rfl

theorem aux986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 986 ↔ endC2 t A B {0,1,2} {4,5,6} 3 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 986 (by decide)]
  rfl

theorem aux987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 987 ↔ endC2 t A B {0,1,2} {4,5,6} 3 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 987 (by decide)]
  rfl

theorem aux988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 988 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 988 (by decide)]
  rfl

theorem aux989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 989 ↔ endC3b t A B {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 989 (by decide)]
  rfl

theorem aux990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 990 ↔ ordFull t A {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 990 (by decide)]
  rfl

theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ ordFull t A {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ endFull t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

theorem aux993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 993 ↔ endC1 t A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 993 (by decide)]
  rfl

theorem aux994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 994 ↔ endC2 t B A {0,1,2} {4,5,6} 3 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 994 (by decide)]
  rfl

theorem aux995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 995 ↔ endC2 t B A {0,1,2} {4,5,6} 3 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 995 (by decide)]
  rfl

theorem aux996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 996 ↔ endC2 t B A {0,1,2} {4,5,6} 3 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 996 (by decide)]
  rfl

theorem aux997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 997 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 997 (by decide)]
  rfl

theorem aux998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 998 ↔ endC3b t B A {0,1,2} {4,5,6} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 998 (by decide)]
  rfl

theorem aux999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 999 ↔ ordFull t B {0,1,2} {4,5,6} 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 999 (by decide)]
  rfl

theorem aux1000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1000 ↔ ordFull t B {0,1,2} {4,5,6} 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1000 (by decide)]
  rfl

theorem aux1001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1001 ↔ ordFull t A {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1001 (by decide)]
  rfl

theorem aux1002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1002 ↔ ordFull t A {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1002 (by decide)]
  rfl

theorem aux1003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1003 ↔ endFull t A B {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1003 (by decide)]
  rfl

theorem aux1004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1004 ↔ endC1 t B {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1004 (by decide)]
  rfl

theorem aux1005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1005 ↔ endC2 t A B {4,5,6} {0,1,2} 3 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1005 (by decide)]
  rfl

theorem aux1006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1006 ↔ endC2 t A B {4,5,6} {0,1,2} 3 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1006 (by decide)]
  rfl

theorem aux1007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1007 ↔ endC2 t A B {4,5,6} {0,1,2} 3 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1007 (by decide)]
  rfl

theorem aux1008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1008 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1008 (by decide)]
  rfl

theorem aux1009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1009 ↔ endC3b t A B {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1009 (by decide)]
  rfl

theorem aux1010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1010 ↔ ordFull t B {4,5,6} {0,1,2} 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1010 (by decide)]
  rfl

theorem aux1011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1011 ↔ ordFull t B {4,5,6} {0,1,2} 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1011 (by decide)]
  rfl

theorem aux1012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1012 ↔ endFull t B A {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1012 (by decide)]
  rfl

theorem aux1013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1013 ↔ endC1 t A {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1013 (by decide)]
  rfl

theorem aux1014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1014 ↔ endC2 t B A {4,5,6} {0,1,2} 3 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1014 (by decide)]
  rfl

theorem aux1015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1015 ↔ endC2 t B A {4,5,6} {0,1,2} 3 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1015 (by decide)]
  rfl

theorem aux1016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1016 ↔ endC2 t B A {4,5,6} {0,1,2} 3 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1016 (by decide)]
  rfl

theorem aux1017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1017 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1017 (by decide)]
  rfl

theorem aux1018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1018 ↔ endC3b t B A {4,5,6} {0,1,2} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1018 (by decide)]
  rfl

theorem aux1019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1019 ↔ endFull t A B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1019 (by decide)]
  rfl

theorem aux1020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1020 ↔ endC1 t B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1020 (by decide)]
  rfl

theorem aux1021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1021 ↔ endC2 t A B {0,1,3} {2,5,6} 4 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1021 (by decide)]
  rfl

theorem aux1022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1022 ↔ endC2 t A B {0,1,3} {2,5,6} 4 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1022 (by decide)]
  rfl

theorem aux1023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1023 ↔ endC2 t A B {0,1,3} {2,5,6} 4 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1023 (by decide)]
  rfl

theorem aux1024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1024 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1024 (by decide)]
  rfl

theorem aux1025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1025 ↔ endC3b t A B {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1025 (by decide)]
  rfl

theorem aux1026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1026 ↔ ordFull t A {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1026 (by decide)]
  rfl

theorem aux1027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1027 ↔ ordFull t A {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1027 (by decide)]
  rfl

theorem aux1028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1028 ↔ endFull t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1028 (by decide)]
  rfl

theorem aux1029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1029 ↔ endC1 t A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1029 (by decide)]
  rfl

theorem aux1030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1030 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1030 (by decide)]
  rfl

theorem aux1031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1031 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1031 (by decide)]
  rfl

theorem aux1032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1032 ↔ endC2 t B A {0,1,3} {2,5,6} 4 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1032 (by decide)]
  rfl

theorem aux1033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1033 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1033 (by decide)]
  rfl

theorem aux1034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1034 ↔ endC3b t B A {0,1,3} {2,5,6} 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1034 (by decide)]
  rfl

theorem aux1035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1035 ↔ ordFull t B {0,1,3} {2,5,6} 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1035 (by decide)]
  rfl

theorem aux1036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1036 ↔ ordFull t B {0,1,3} {2,5,6} 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1036 (by decide)]
  rfl

theorem aux1037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1037 ↔ ordFull t A {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1037 (by decide)]
  rfl

theorem aux1038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1038 ↔ ordFull t A {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1038 (by decide)]
  rfl

theorem aux1039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1039 ↔ endFull t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1039 (by decide)]
  rfl

theorem aux1040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1040 ↔ endC1 t B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1040 (by decide)]
  rfl

theorem aux1041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1041 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1041 (by decide)]
  rfl

theorem aux1042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1042 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1042 (by decide)]
  rfl

theorem aux1043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1043 ↔ endC2 t A B {2,5,6} {0,1,3} 4 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1043 (by decide)]
  rfl

theorem aux1044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1044 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1044 (by decide)]
  rfl

theorem aux1045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1045 ↔ endC3b t A B {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1045 (by decide)]
  rfl

theorem aux1046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1046 ↔ ordFull t B {2,5,6} {0,1,3} 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1046 (by decide)]
  rfl

theorem aux1047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1047 ↔ ordFull t B {2,5,6} {0,1,3} 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1047 (by decide)]
  rfl

theorem aux1048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1048 ↔ endFull t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1048 (by decide)]
  rfl

theorem aux1049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1049 ↔ endC1 t A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1049 (by decide)]
  rfl

theorem aux1050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1050 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1050 (by decide)]
  rfl

theorem aux1051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1051 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1051 (by decide)]
  rfl

theorem aux1052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1052 ↔ endC2 t B A {2,5,6} {0,1,3} 4 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1052 (by decide)]
  rfl

theorem aux1053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1053 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1053 (by decide)]
  rfl

theorem aux1054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1054 ↔ endC3b t B A {2,5,6} {0,1,3} 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1054 (by decide)]
  rfl

theorem aux1055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1055 ↔ endFull t A B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1055 (by decide)]
  rfl

theorem aux1056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1056 ↔ endC1 t B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1056 (by decide)]
  rfl

theorem aux1057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1057 ↔ endC2 t A B {0,1,3} {4,5,6} 2 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1057 (by decide)]
  rfl

theorem aux1058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1058 ↔ endC2 t A B {0,1,3} {4,5,6} 2 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1058 (by decide)]
  rfl

theorem aux1059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1059 ↔ endC2 t A B {0,1,3} {4,5,6} 2 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1059 (by decide)]
  rfl

theorem aux1060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1060 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1060 (by decide)]
  rfl

theorem aux1061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1061 ↔ endC3b t A B {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1061 (by decide)]
  rfl

theorem aux1062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1062 ↔ ordFull t A {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1062 (by decide)]
  rfl

theorem aux1063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1063 ↔ ordFull t A {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1063 (by decide)]
  rfl

theorem aux1064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1064 ↔ endFull t B A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1064 (by decide)]
  rfl

theorem aux1065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1065 ↔ endC1 t A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1065 (by decide)]
  rfl

theorem aux1066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1066 ↔ endC2 t B A {0,1,3} {4,5,6} 2 4 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1066 (by decide)]
  rfl

theorem aux1067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1067 ↔ endC2 t B A {0,1,3} {4,5,6} 2 4 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1067 (by decide)]
  rfl

theorem aux1068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1068 ↔ endC2 t B A {0,1,3} {4,5,6} 2 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1068 (by decide)]
  rfl

theorem aux1069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1069 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1069 (by decide)]
  rfl

theorem aux1070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1070 ↔ endC3b t B A {0,1,3} {4,5,6} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1070 (by decide)]
  rfl

theorem aux1071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1071 ↔ ordFull t B {0,1,3} {4,5,6} 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1071 (by decide)]
  rfl

theorem aux1072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1072 ↔ ordFull t B {0,1,3} {4,5,6} 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1072 (by decide)]
  rfl

theorem aux1073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1073 ↔ ordFull t A {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1073 (by decide)]
  rfl

theorem aux1074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1074 ↔ ordFull t A {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1074 (by decide)]
  rfl

theorem aux1075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1075 ↔ endFull t A B {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1075 (by decide)]
  rfl

theorem aux1076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1076 ↔ endC1 t B {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1076 (by decide)]
  rfl

theorem aux1077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1077 ↔ endC2 t A B {4,5,6} {0,1,3} 2 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1077 (by decide)]
  rfl

theorem aux1078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1078 ↔ endC2 t A B {4,5,6} {0,1,3} 2 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1078 (by decide)]
  rfl

theorem aux1079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1079 ↔ endC2 t A B {4,5,6} {0,1,3} 2 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1079 (by decide)]
  rfl

theorem aux1080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1080 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1080 (by decide)]
  rfl

theorem aux1081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1081 ↔ endC3b t A B {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1081 (by decide)]
  rfl

theorem aux1082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1082 ↔ ordFull t B {4,5,6} {0,1,3} 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1082 (by decide)]
  rfl

theorem aux1083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1083 ↔ ordFull t B {4,5,6} {0,1,3} 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1083 (by decide)]
  rfl

theorem aux1084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1084 ↔ endFull t B A {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1084 (by decide)]
  rfl

theorem aux1085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1085 ↔ endC1 t A {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1085 (by decide)]
  rfl

theorem aux1086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1086 ↔ endC2 t B A {4,5,6} {0,1,3} 2 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1086 (by decide)]
  rfl

theorem aux1087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1087 ↔ endC2 t B A {4,5,6} {0,1,3} 2 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1087 (by decide)]
  rfl

theorem aux1088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1088 ↔ endC2 t B A {4,5,6} {0,1,3} 2 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1088 (by decide)]
  rfl

theorem aux1089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1089 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1089 (by decide)]
  rfl

theorem aux1090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1090 ↔ endC3b t B A {4,5,6} {0,1,3} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1090 (by decide)]
  rfl

theorem aux1091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1091 ↔ endFull t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1091 (by decide)]
  rfl

theorem aux1092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1092 ↔ endC1 t B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1092 (by decide)]
  rfl

theorem aux1093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1093 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1093 (by decide)]
  rfl

theorem aux1094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1094 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1094 (by decide)]
  rfl

theorem aux1095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1095 ↔ endC2 t A B {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1095 (by decide)]
  rfl

theorem aux1096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1096 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1096 (by decide)]
  rfl

theorem aux1097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1097 ↔ endC3b t A B {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1097 (by decide)]
  rfl

theorem aux1098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1098 ↔ ordFull t A {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1098 (by decide)]
  rfl

theorem aux1099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1099 ↔ ordFull t A {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1099 (by decide)]
  rfl

theorem aux1100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1100 ↔ endFull t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1100 (by decide)]
  rfl

theorem aux1101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1101 ↔ endC1 t A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1101 (by decide)]
  rfl

theorem aux1102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1102 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1102 (by decide)]
  rfl

theorem aux1103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1103 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1103 (by decide)]
  rfl

theorem aux1104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1104 ↔ endC2 t B A {0,1,4} {2,5,6} 3 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1104 (by decide)]
  rfl

theorem aux1105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1105 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1105 (by decide)]
  rfl

theorem aux1106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1106 ↔ endC3b t B A {0,1,4} {2,5,6} 3 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1106 (by decide)]
  rfl

theorem aux1107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1107 ↔ ordFull t B {0,1,4} {2,5,6} 3 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1107 (by decide)]
  rfl

theorem aux1108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1108 ↔ ordFull t B {0,1,4} {2,5,6} 3 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1108 (by decide)]
  rfl

theorem aux1109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1109 ↔ ordFull t A {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1109 (by decide)]
  rfl

theorem aux1110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1110 ↔ ordFull t A {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1110 (by decide)]
  rfl

theorem aux1111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1111 ↔ endFull t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1111 (by decide)]
  rfl

theorem aux1112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1112 ↔ endC1 t B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1112 (by decide)]
  rfl

theorem aux1113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1113 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1113 (by decide)]
  rfl

theorem aux1114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1114 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1114 (by decide)]
  rfl

theorem aux1115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1115 ↔ endC2 t A B {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1115 (by decide)]
  rfl

theorem aux1116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1116 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1116 (by decide)]
  rfl

theorem aux1117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1117 ↔ endC3b t A B {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1117 (by decide)]
  rfl

theorem aux1118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1118 ↔ ordFull t B {2,5,6} {0,1,4} 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1118 (by decide)]
  rfl

theorem aux1119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1119 ↔ ordFull t B {2,5,6} {0,1,4} 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1119 (by decide)]
  rfl

theorem aux1120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1120 ↔ endFull t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1120 (by decide)]
  rfl

theorem aux1121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1121 ↔ endC1 t A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1121 (by decide)]
  rfl

theorem aux1122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1122 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 2 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1122 (by decide)]
  rfl

theorem aux1123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1123 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1123 (by decide)]
  rfl

theorem aux1124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1124 ↔ endC2 t B A {2,5,6} {0,1,4} 3 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1124 (by decide)]
  rfl

theorem aux1125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1125 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1125 (by decide)]
  rfl

theorem aux1126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1126 ↔ endC3b t B A {2,5,6} {0,1,4} 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1126 (by decide)]
  rfl

theorem aux1127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1127 ↔ endFull t A B {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1127 (by decide)]
  rfl

theorem aux1128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1128 ↔ endC1 t B {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1128 (by decide)]
  rfl

theorem aux1129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1129 ↔ endC2 t A B {0,1,4} {3,5,6} 2 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1129 (by decide)]
  rfl

theorem aux1130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1130 ↔ endC2 t A B {0,1,4} {3,5,6} 2 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1130 (by decide)]
  rfl

theorem aux1131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1131 ↔ endC2 t A B {0,1,4} {3,5,6} 2 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1131 (by decide)]
  rfl

theorem aux1132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1132 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1132 (by decide)]
  rfl

theorem aux1133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1133 ↔ endC3b t A B {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1133 (by decide)]
  rfl

theorem aux1134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1134 ↔ ordFull t A {0,1,4} {3,5,6} 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1134 (by decide)]
  rfl

theorem aux1135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1135 ↔ ordFull t A {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1135 (by decide)]
  rfl

theorem aux1136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1136 ↔ endFull t B A {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1136 (by decide)]
  rfl

theorem aux1137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1137 ↔ endC1 t A {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1137 (by decide)]
  rfl

theorem aux1138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1138 ↔ endC2 t B A {0,1,4} {3,5,6} 2 3 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1138 (by decide)]
  rfl

theorem aux1139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1139 ↔ endC2 t B A {0,1,4} {3,5,6} 2 3 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1139 (by decide)]
  rfl

theorem aux1140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1140 ↔ endC2 t B A {0,1,4} {3,5,6} 2 3 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1140 (by decide)]
  rfl

theorem aux1141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1141 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1141 (by decide)]
  rfl

theorem aux1142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1142 ↔ endC3b t B A {0,1,4} {3,5,6} 2 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1142 (by decide)]
  rfl

theorem aux1143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1143 ↔ ordFull t B {0,1,4} {3,5,6} 2 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1143 (by decide)]
  rfl

theorem aux1144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1144 ↔ ordFull t B {0,1,4} {3,5,6} 2 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1144 (by decide)]
  rfl

theorem aux1145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1145 ↔ ordFull t A {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1145 (by decide)]
  rfl

theorem aux1146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1146 ↔ ordFull t A {3,5,6} {0,1,4} 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1146 (by decide)]
  rfl

theorem aux1147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1147 ↔ endFull t A B {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1147 (by decide)]
  rfl

theorem aux1148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1148 ↔ endC1 t B {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1148 (by decide)]
  rfl

theorem aux1149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1149 ↔ endC2 t A B {3,5,6} {0,1,4} 2 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1149 (by decide)]
  rfl

theorem aux1150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1150 ↔ endC2 t A B {3,5,6} {0,1,4} 2 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1150 (by decide)]
  rfl

theorem aux1151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1151 ↔ endC2 t A B {3,5,6} {0,1,4} 2 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1151 (by decide)]
  rfl

theorem aux1152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1152 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1152 (by decide)]
  rfl

theorem aux1153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1153 ↔ endC3b t A B {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1153 (by decide)]
  rfl

theorem aux1154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1154 ↔ ordFull t B {3,5,6} {0,1,4} 2 0 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1154 (by decide)]
  rfl

theorem aux1155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1155 ↔ ordFull t B {3,5,6} {0,1,4} 2 1 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1155 (by decide)]
  rfl

theorem aux1156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1156 ↔ endFull t B A {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1156 (by decide)]
  rfl

theorem aux1157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1157 ↔ endC1 t A {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1157 (by decide)]
  rfl

theorem aux1158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1158 ↔ endC2 t B A {3,5,6} {0,1,4} 2 4 3 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1158 (by decide)]
  rfl

theorem aux1159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1159 ↔ endC2 t B A {3,5,6} {0,1,4} 2 4 5 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1159 (by decide)]
  rfl

theorem aux1160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1160 ↔ endC2 t B A {3,5,6} {0,1,4} 2 4 6 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1160 (by decide)]
  rfl

theorem aux1161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1161 ↔ False := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1161 (by decide)]
  rfl

theorem aux1162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1162 ↔ endC3b t B A {3,5,6} {0,1,4} 2 4 := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1162 (by decide)]
  rfl

theorem aux1191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1191 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1191 (by decide)]
  rfl

theorem aux1223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1223 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1223 (by decide)]
  rfl

theorem aux1225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1225 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1225 (by decide)]
  rfl

theorem aux1227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1227 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1227 (by decide)]
  rfl

theorem aux1229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1229 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1229 (by decide)]
  rfl

theorem aux1231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1231 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1231 (by decide)]
  rfl

theorem aux1233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1233 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1233 (by decide)]
  rfl

theorem aux1235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1235 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1235 (by decide)]
  rfl

theorem aux1237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1237 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1237 (by decide)]
  rfl

theorem aux1239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1239 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1239 (by decide)]
  rfl

theorem aux1241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1241 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1241 (by decide)]
  rfl

theorem aux1243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1243 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1243 (by decide)]
  rfl

theorem aux1245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1245 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1245 (by decide)]
  rfl

theorem aux1247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1247 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1247 (by decide)]
  rfl

theorem aux1249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1249 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1249 (by decide)]
  rfl

theorem aux1251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1251 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1251 (by decide)]
  rfl

theorem aux1253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1253 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1253 (by decide)]
  rfl

theorem aux1255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1255 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1255 (by decide)]
  rfl

theorem aux1257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1257 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1257 (by decide)]
  rfl

theorem aux1259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1259 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1259 (by decide)]
  rfl

theorem aux1261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1261 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1261 (by decide)]
  rfl

theorem aux1263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1263 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1263 (by decide)]
  rfl

theorem aux1265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1265 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1265 (by decide)]
  rfl

theorem aux1267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1267 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1267 (by decide)]
  rfl

theorem aux1269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1269 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1269 (by decide)]
  rfl

theorem aux1271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1271 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1271 (by decide)]
  rfl

theorem aux1273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1273 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1273 (by decide)]
  rfl

theorem aux1279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1279 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1279 (by decide)]
  rfl

theorem aux1281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1281 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1281 (by decide)]
  rfl

theorem aux1283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1283 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1283 (by decide)]
  rfl

theorem aux1285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1285 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1285 (by decide)]
  rfl

theorem aux1287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1287 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1287 (by decide)]
  rfl

theorem aux1289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1289 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1289 (by decide)]
  rfl

theorem aux1291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1291 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1291 (by decide)]
  rfl

theorem aux1293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1293 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1293 (by decide)]
  rfl

theorem aux1295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1295 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1295 (by decide)]
  rfl

theorem aux1297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1297 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1297 (by decide)]
  rfl

theorem aux1299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1299 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1299 (by decide)]
  rfl

theorem aux1301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1301 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1301 (by decide)]
  rfl

theorem aux1303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1303 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1303 (by decide)]
  rfl

theorem aux1305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1305 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1305 (by decide)]
  rfl

theorem aux1307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1307 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1307 (by decide)]
  rfl

theorem aux1309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1309 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1309 (by decide)]
  rfl

theorem aux1311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1311 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1311 (by decide)]
  rfl

theorem aux1313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1313 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1313 (by decide)]
  rfl

theorem aux1315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1315 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1315 (by decide)]
  rfl

theorem aux1317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1317 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1317 (by decide)]
  rfl

theorem aux1319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1319 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1319 (by decide)]
  rfl

theorem aux1321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1321 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1321 (by decide)]
  rfl

theorem aux1323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1323 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1323 (by decide)]
  rfl

theorem aux1325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1325 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1325 (by decide)]
  rfl

theorem aux1327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1327 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1327 (by decide)]
  rfl

theorem aux1329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1329 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1329 (by decide)]
  rfl

theorem aux1335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1335 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1335 (by decide)]
  rfl

theorem aux1337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1337 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1337 (by decide)]
  rfl

theorem aux1339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1339 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1339 (by decide)]
  rfl

theorem aux1341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1341 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1341 (by decide)]
  rfl

theorem aux1343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1343 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1343 (by decide)]
  rfl

theorem aux1345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1345 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1345 (by decide)]
  rfl

theorem aux1347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1347 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1347 (by decide)]
  rfl

theorem aux1349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1349 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1349 (by decide)]
  rfl

theorem aux1355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1355 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1355 (by decide)]
  rfl

theorem aux1357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1357 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1357 (by decide)]
  rfl

theorem aux1359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1359 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1359 (by decide)]
  rfl

theorem aux1361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1361 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1361 (by decide)]
  rfl

theorem aux1367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1367 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1367 (by decide)]
  rfl

theorem aux1369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1369 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1369 (by decide)]
  rfl

theorem aux1371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1371 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1371 (by decide)]
  rfl

theorem aux1373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1373 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1373 (by decide)]
  rfl

theorem aux1377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1377 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1377 (by decide)]
  rfl

theorem aux1379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1379 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1379 (by decide)]
  rfl

theorem aux1391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1391 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1391 (by decide)]
  rfl

theorem aux1393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1393 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1393 (by decide)]
  rfl

theorem aux1395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1395 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1395 (by decide)]
  rfl

theorem aux1397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1397 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1397 (by decide)]
  rfl

theorem aux1399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1399 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1399 (by decide)]
  rfl

theorem aux1401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1401 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1401 (by decide)]
  rfl

theorem aux1403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1403 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1403 (by decide)]
  rfl

theorem aux1405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1405 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1405 (by decide)]
  rfl

theorem aux1407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1407 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1407 (by decide)]
  rfl

theorem aux1409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1409 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1409 (by decide)]
  rfl

theorem aux1411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1411 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1411 (by decide)]
  rfl

theorem aux1413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1413 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1413 (by decide)]
  rfl

theorem aux1415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1415 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1415 (by decide)]
  rfl

theorem aux1417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1417 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1417 (by decide)]
  rfl

theorem aux1419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1419 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1419 (by decide)]
  rfl

theorem aux1421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1421 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1421 (by decide)]
  rfl

theorem aux1423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1423 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1423 (by decide)]
  rfl

theorem aux1425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1425 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1425 (by decide)]
  rfl

theorem aux1427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1427 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1427 (by decide)]
  rfl

theorem aux1429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1429 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1429 (by decide)]
  rfl

theorem aux1431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1431 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1431 (by decide)]
  rfl

theorem aux1433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1433 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1433 (by decide)]
  rfl

theorem aux1435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1435 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1435 (by decide)]
  rfl

theorem aux1437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1437 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1437 (by decide)]
  rfl

theorem aux1439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1439 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1439 (by decide)]
  rfl

theorem aux1441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1441 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1441 (by decide)]
  rfl

theorem aux1447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1447 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1447 (by decide)]
  rfl

theorem aux1449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1449 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1449 (by decide)]
  rfl

theorem aux1451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1451 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1451 (by decide)]
  rfl

theorem aux1453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1453 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1453 (by decide)]
  rfl

theorem aux1455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1455 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1455 (by decide)]
  rfl

theorem aux1457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1457 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1457 (by decide)]
  rfl

theorem aux1459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1459 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1459 (by decide)]
  rfl

theorem aux1461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1461 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1461 (by decide)]
  rfl

theorem aux1467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1467 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1467 (by decide)]
  rfl

theorem aux1469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1469 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1469 (by decide)]
  rfl

theorem aux1471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1471 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1471 (by decide)]
  rfl

theorem aux1473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1473 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1473 (by decide)]
  rfl

theorem aux1479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1479 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1479 (by decide)]
  rfl

theorem aux1481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1481 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1481 (by decide)]
  rfl

theorem aux1483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1483 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1483 (by decide)]
  rfl

theorem aux1485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1485 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1485 (by decide)]
  rfl

theorem aux1503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1503 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1503 (by decide)]
  rfl

theorem aux1505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1505 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1505 (by decide)]
  rfl

theorem aux1507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1507 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1507 (by decide)]
  rfl

theorem aux1509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1509 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1509 (by decide)]
  rfl

theorem aux1511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1511 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1511 (by decide)]
  rfl

theorem aux1513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1513 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1513 (by decide)]
  rfl

theorem aux1515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1515 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1515 (by decide)]
  rfl

theorem aux1517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1517 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1517 (by decide)]
  rfl

theorem aux1519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1519 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1519 (by decide)]
  rfl

theorem aux1523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1523 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1523 (by decide)]
  rfl

theorem aux1525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1525 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1525 (by decide)]
  rfl

theorem aux1527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1527 ↔ Paired.Projects G t B (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1527 (by decide)]
  rfl

theorem aux1529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1529 ↔ Paired.Projects G t A (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1529 (by decide)]
  rfl

theorem aux1535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1535 ↔ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1535 (by decide)]
  rfl

theorem aux1537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1537 ↔ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1537 (by decide)]
  rfl

theorem aux1539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1539 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1539 (by decide)]
  rfl

theorem aux1541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1541 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1541 (by decide)]
  rfl

theorem aux1625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1625 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1625 (by decide)]
  rfl

theorem aux1627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1627 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1627 (by decide)]
  rfl

theorem aux1629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1629 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1629 (by decide)]
  rfl

theorem aux1631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1631 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1631 (by decide)]
  rfl

theorem aux1633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1633 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1633 (by decide)]
  rfl

theorem aux1635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1635 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1635 (by decide)]
  rfl

theorem aux1637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1637 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1637 (by decide)]
  rfl

theorem aux1639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1639 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1639 (by decide)]
  rfl

theorem aux1641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1641 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1641 (by decide)]
  rfl

theorem aux1643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1643 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1643 (by decide)]
  rfl

theorem aux1645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1645 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1645 (by decide)]
  rfl

theorem aux1647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1647 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1647 (by decide)]
  rfl

theorem aux1649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1649 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1649 (by decide)]
  rfl

theorem aux1651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1651 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1651 (by decide)]
  rfl

theorem aux1667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1667 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1667 (by decide)]
  rfl

theorem aux1669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1669 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1669 (by decide)]
  rfl

theorem aux1671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1671 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1671 (by decide)]
  rfl

theorem aux1673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1673 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1673 (by decide)]
  rfl

theorem aux1675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1675 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1675 (by decide)]
  rfl

theorem aux1677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1677 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1677 (by decide)]
  rfl

theorem aux1679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1679 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1679 (by decide)]
  rfl

theorem aux1681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1681 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1681 (by decide)]
  rfl

theorem aux1683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1683 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1683 (by decide)]
  rfl

theorem aux1685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1685 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1685 (by decide)]
  rfl

theorem aux1687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1687 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1687 (by decide)]
  rfl

theorem aux1689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1689 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1689 (by decide)]
  rfl

theorem aux1691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1691 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1691 (by decide)]
  rfl

theorem aux1693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1693 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1693 (by decide)]
  rfl

theorem aux1709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1709 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1709 (by decide)]
  rfl

theorem aux1711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1711 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1711 (by decide)]
  rfl

theorem aux1713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1713 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1713 (by decide)]
  rfl

theorem aux1715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1715 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1715 (by decide)]
  rfl

theorem aux1717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1717 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1717 (by decide)]
  rfl

theorem aux1719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1719 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1719 (by decide)]
  rfl

theorem aux1725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1725 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1725 (by decide)]
  rfl

theorem aux1727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1727 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1727 (by decide)]
  rfl

theorem aux1729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1729 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1729 (by decide)]
  rfl

theorem aux1731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1731 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1731 (by decide)]
  rfl

theorem aux1751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1751 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1751 (by decide)]
  rfl

theorem aux1753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1753 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1753 (by decide)]
  rfl

theorem aux1755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1755 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1755 (by decide)]
  rfl

theorem aux1757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1757 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1757 (by decide)]
  rfl

theorem aux1759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1759 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1759 (by decide)]
  rfl

theorem aux1761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1761 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1761 (by decide)]
  rfl

theorem aux1763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1763 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1763 (by decide)]
  rfl

theorem aux1765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1765 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1765 (by decide)]
  rfl

theorem aux1767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1767 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1767 (by decide)]
  rfl

theorem aux1769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1769 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1769 (by decide)]
  rfl

theorem aux1771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1771 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1771 (by decide)]
  rfl

theorem aux1773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1773 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1773 (by decide)]
  rfl

theorem aux1775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1775 ↔ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1775 (by decide)]
  rfl

theorem aux1777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1777 ↔ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1777 (by decide)]
  rfl

theorem aux1793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1793 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1793 (by decide)]
  rfl

theorem aux1795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1795 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1795 (by decide)]
  rfl

theorem aux1797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1797 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1797 (by decide)]
  rfl

theorem aux1799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1799 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1799 (by decide)]
  rfl

theorem aux1801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1801 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1801 (by decide)]
  rfl

theorem aux1803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1803 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1803 (by decide)]
  rfl

theorem aux1809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1809 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1809 (by decide)]
  rfl

theorem aux1811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1811 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1811 (by decide)]
  rfl

theorem aux1813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1813 ↔ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1813 (by decide)]
  rfl

theorem aux1815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1815 ↔ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1815 (by decide)]
  rfl

theorem aux1835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1835 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1835 (by decide)]
  rfl

theorem aux1837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1837 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1837 (by decide)]
  rfl

theorem aux1839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1839 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1839 (by decide)]
  rfl

theorem aux1841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1841 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1841 (by decide)]
  rfl

theorem aux1843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1843 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1843 (by decide)]
  rfl

theorem aux1845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1845 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1845 (by decide)]
  rfl

theorem aux1851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1851 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1851 (by decide)]
  rfl

theorem aux1853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1853 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1853 (by decide)]
  rfl

theorem aux1855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1855 ↔ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1855 (by decide)]
  rfl

theorem aux1857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1857 ↔ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 1857 (by decide)]
  rfl

theorem aux2233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2233 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2233 (by decide)]
  rfl

theorem aux2234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2234 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2234 (by decide)]
  rfl

theorem aux2235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2235 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2235 (by decide)]
  rfl

theorem aux2236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2236 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2236 (by decide)]
  rfl

theorem aux2237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2237 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2237 (by decide)]
  rfl

theorem aux2238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2238 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2238 (by decide)]
  rfl

theorem aux2239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2239 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2239 (by decide)]
  rfl

theorem aux2240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2240 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2240 (by decide)]
  rfl

theorem aux2241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2241 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2241 (by decide)]
  rfl

theorem aux2242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2242 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2242 (by decide)]
  rfl

theorem aux2243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2243 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2243 (by decide)]
  rfl

theorem aux2244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2244 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2244 (by decide)]
  rfl

theorem aux2245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2245 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2245 (by decide)]
  rfl

theorem aux2246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2246 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2246 (by decide)]
  rfl

theorem aux2247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2247 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532486) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2247 (by decide)]
  rfl

theorem aux2248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2248 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532486) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2248 (by decide)]
  rfl

theorem aux2249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2249 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2249 (by decide)]
  rfl

theorem aux2250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2250 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2250 (by decide)]
  rfl

theorem aux2251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2251 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2251 (by decide)]
  rfl

theorem aux2252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2252 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2252 (by decide)]
  rfl

theorem aux2253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2253 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2253 (by decide)]
  rfl

theorem aux2254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2254 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2254 (by decide)]
  rfl

theorem aux2255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2255 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532485) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2255 (by decide)]
  rfl

theorem aux2256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2256 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532485) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2256 (by decide)]
  rfl

theorem aux2257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2257 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2257 (by decide)]
  rfl

theorem aux2258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2258 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2258 (by decide)]
  rfl

theorem aux2259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2259 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2259 (by decide)]
  rfl

theorem aux2260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2260 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2260 (by decide)]
  rfl

theorem aux2261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2261 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2261 (by decide)]
  rfl

theorem aux2262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2262 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2262 (by decide)]
  rfl

theorem aux2263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2263 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532484) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2263 (by decide)]
  rfl

theorem aux2264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2264 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532484) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2264 (by decide)]
  rfl

theorem aux2265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2265 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2265 (by decide)]
  rfl

theorem aux2266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2266 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2266 (by decide)]
  rfl

theorem aux2267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2267 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2267 (by decide)]
  rfl

theorem aux2268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2268 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2268 (by decide)]
  rfl

theorem aux2269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2269 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2269 (by decide)]
  rfl

theorem aux2270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2270 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2270 (by decide)]
  rfl

theorem aux2271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2271 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532483) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2271 (by decide)]
  rfl

theorem aux2272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2272 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532483) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2272 (by decide)]
  rfl

theorem aux2273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2273 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2273 (by decide)]
  rfl

theorem aux2274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2274 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2274 (by decide)]
  rfl

theorem aux2275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2275 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2275 (by decide)]
  rfl

theorem aux2276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2276 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2276 (by decide)]
  rfl

theorem aux2277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2277 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2277 (by decide)]
  rfl

theorem aux2278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2278 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2278 (by decide)]
  rfl

theorem aux2279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2279 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532482) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2279 (by decide)]
  rfl

theorem aux2280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2280 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532482) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2280 (by decide)]
  rfl

theorem aux2281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2281 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2281 (by decide)]
  rfl

theorem aux2282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2282 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2282 (by decide)]
  rfl

theorem aux2283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2283 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2283 (by decide)]
  rfl

theorem aux2284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2284 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2284 (by decide)]
  rfl

theorem aux2285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2285 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2285 (by decide)]
  rfl

theorem aux2286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2286 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2286 (by decide)]
  rfl

theorem aux2287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2287 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532481) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2287 (by decide)]
  rfl

theorem aux2288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2288 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 532481) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2288 (by decide)]
  rfl

theorem aux2539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2539 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2539 (by decide)]
  rfl

theorem aux2540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2540 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2540 (by decide)]
  rfl

theorem aux2541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2541 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2541 (by decide)]
  rfl

theorem aux2542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2542 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2542 (by decide)]
  rfl

theorem aux2543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2543 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2543 (by decide)]
  rfl

theorem aux2544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2544 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2544 (by decide)]
  rfl

theorem aux2545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2545 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2545 (by decide)]
  rfl

theorem aux2546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2546 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2546 (by decide)]
  rfl

theorem aux2547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2547 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2547 (by decide)]
  rfl

theorem aux2548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2548 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2548 (by decide)]
  rfl

theorem aux2549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2549 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2549 (by decide)]
  rfl

theorem aux2550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2550 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2550 (by decide)]
  rfl

theorem aux2551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2551 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2551 (by decide)]
  rfl

theorem aux2552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2552 (by decide)]
  rfl

theorem aux2553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2553 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2553 (by decide)]
  rfl

theorem aux2554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2554 (by decide)]
  rfl

theorem aux2555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2555 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2555 (by decide)]
  rfl

theorem aux2556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2556 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2556 (by decide)]
  rfl

theorem aux2557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2557 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2557 (by decide)]
  rfl

theorem aux2558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2558 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2558 (by decide)]
  rfl

theorem aux2559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2559 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2559 (by decide)]
  rfl

theorem aux2560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2560 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2560 (by decide)]
  rfl

theorem aux2561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2561 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2561 (by decide)]
  rfl

theorem aux2562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2562 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2562 (by decide)]
  rfl

theorem aux2563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2563 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2563 (by decide)]
  rfl

theorem aux2564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2564 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2564 (by decide)]
  rfl

theorem aux2565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2565 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2565 (by decide)]
  rfl

theorem aux2566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2566 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2566 (by decide)]
  rfl

theorem aux2567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2567 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2567 (by decide)]
  rfl

theorem aux2568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2568 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2568 (by decide)]
  rfl

theorem aux2569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2569 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2569 (by decide)]
  rfl

theorem aux2570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2570 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2570 (by decide)]
  rfl

theorem aux2571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2571 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2571 (by decide)]
  rfl

theorem aux2572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2572 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2572 (by decide)]
  rfl

theorem aux2573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2573 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2573 (by decide)]
  rfl

theorem aux2574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2574 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2574 (by decide)]
  rfl

theorem aux2575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2575 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2575 (by decide)]
  rfl

theorem aux2576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2576 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2576 (by decide)]
  rfl

theorem aux2577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2577 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2577 (by decide)]
  rfl

theorem aux2578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2578 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2578 (by decide)]
  rfl

theorem aux2579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2579 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2579 (by decide)]
  rfl

theorem aux2580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2580 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2580 (by decide)]
  rfl

theorem aux2581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2581 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2581 (by decide)]
  rfl

theorem aux2582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2582 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2582 (by decide)]
  rfl

theorem aux2583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2583 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2583 (by decide)]
  rfl

theorem aux2584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2584 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2584 (by decide)]
  rfl

theorem aux2585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2585 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2585 (by decide)]
  rfl

theorem aux2586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2586 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2586 (by decide)]
  rfl

theorem aux2587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2587 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2587 (by decide)]
  rfl

theorem aux2588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2588 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2588 (by decide)]
  rfl

theorem aux2589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2589 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2589 (by decide)]
  rfl

theorem aux2590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2590 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2590 (by decide)]
  rfl

theorem aux2591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2591 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2591 (by decide)]
  rfl

theorem aux2592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2592 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2592 (by decide)]
  rfl

theorem aux2593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2593 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2593 (by decide)]
  rfl

theorem aux2594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2594 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2594 (by decide)]
  rfl

theorem aux2595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2595 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2595 (by decide)]
  rfl

theorem aux2596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2596 (by decide)]
  rfl

theorem aux2597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2597 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2597 (by decide)]
  rfl

theorem aux2598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2598 (by decide)]
  rfl

theorem aux2599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2599 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2599 (by decide)]
  rfl

theorem aux2600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2600 (by decide)]
  rfl

theorem aux2601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2601 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2601 (by decide)]
  rfl

theorem aux2602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2602 (by decide)]
  rfl

theorem aux2603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2603 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2603 (by decide)]
  rfl

theorem aux2604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2604 (by decide)]
  rfl

theorem aux2605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2605 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2605 (by decide)]
  rfl

theorem aux2606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2606 (by decide)]
  rfl

theorem aux2607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2607 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2607 (by decide)]
  rfl

theorem aux2608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2608 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2608 (by decide)]
  rfl

theorem aux2609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2609 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2609 (by decide)]
  rfl

theorem aux2610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2610 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2610 (by decide)]
  rfl

theorem aux2611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2611 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2611 (by decide)]
  rfl

theorem aux2612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2612 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2612 (by decide)]
  rfl

theorem aux2613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2613 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2613 (by decide)]
  rfl

theorem aux2614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2614 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2614 (by decide)]
  rfl

theorem aux2615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2615 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2615 (by decide)]
  rfl

theorem aux2616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2616 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2616 (by decide)]
  rfl

theorem aux2617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2617 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2617 (by decide)]
  rfl

theorem aux2618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2618 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2618 (by decide)]
  rfl

theorem aux2619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2619 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2619 (by decide)]
  rfl

theorem aux2620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2620 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2620 (by decide)]
  rfl

theorem aux2621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2621 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2621 (by decide)]
  rfl

theorem aux2622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2622 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2622 (by decide)]
  rfl

theorem aux2623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2623 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2623 (by decide)]
  rfl

theorem aux2624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2624 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2624 (by decide)]
  rfl

theorem aux2625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2625 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2625 (by decide)]
  rfl

theorem aux2626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2626 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2626 (by decide)]
  rfl

theorem aux2627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2627 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2627 (by decide)]
  rfl

theorem aux2628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2628 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2628 (by decide)]
  rfl

theorem aux2629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2629 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2629 (by decide)]
  rfl

theorem aux2630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2630 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2630 (by decide)]
  rfl

theorem aux2631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2631 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2631 (by decide)]
  rfl

theorem aux2632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2632 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2632 (by decide)]
  rfl

theorem aux2633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2633 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2633 (by decide)]
  rfl

theorem aux2634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2634 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2634 (by decide)]
  rfl

theorem aux2635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2635 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2635 (by decide)]
  rfl

theorem aux2636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2636 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2636 (by decide)]
  rfl

theorem aux2637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2637 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2637 (by decide)]
  rfl

theorem aux2638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2638 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2638 (by decide)]
  rfl

theorem aux2639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2639 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2639 (by decide)]
  rfl

theorem aux2640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2640 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2640 (by decide)]
  rfl

theorem aux2641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2641 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2641 (by decide)]
  rfl

theorem aux2642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2642 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2642 (by decide)]
  rfl

theorem aux2643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2643 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2643 (by decide)]
  rfl

theorem aux2644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2644 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2644 (by decide)]
  rfl

theorem aux2645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2645 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2645 (by decide)]
  rfl

theorem aux2646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2646 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2646 (by decide)]
  rfl

theorem aux2647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2647 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2647 (by decide)]
  rfl

theorem aux2648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2648 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2648 (by decide)]
  rfl

theorem aux2649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2649 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2649 (by decide)]
  rfl

theorem aux2650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2650 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2650 (by decide)]
  rfl

theorem aux2651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2651 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532486) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2651 (by decide)]
  rfl

theorem aux2652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532486) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2652 (by decide)]
  rfl

theorem aux2653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2653 (by decide)]
  rfl

theorem aux2654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2654 (by decide)]
  rfl

theorem aux2655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2655 (by decide)]
  rfl

theorem aux2656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2656 (by decide)]
  rfl

theorem aux2657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2657 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2657 (by decide)]
  rfl

theorem aux2658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2658 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2658 (by decide)]
  rfl

theorem aux2659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2659 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532485) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2659 (by decide)]
  rfl

theorem aux2660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532485) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2660 (by decide)]
  rfl

theorem aux2661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2661 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2661 (by decide)]
  rfl

theorem aux2662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2662 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2662 (by decide)]
  rfl

theorem aux2663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2663 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2663 (by decide)]
  rfl

theorem aux2664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2664 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2664 (by decide)]
  rfl

theorem aux2665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2665 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2665 (by decide)]
  rfl

theorem aux2666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2666 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2666 (by decide)]
  rfl

theorem aux2667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2667 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532484) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2667 (by decide)]
  rfl

theorem aux2668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2668 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532484) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2668 (by decide)]
  rfl

theorem aux2669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2669 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2669 (by decide)]
  rfl

theorem aux2670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2670 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2670 (by decide)]
  rfl

theorem aux2671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2671 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2671 (by decide)]
  rfl

theorem aux2672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2672 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2672 (by decide)]
  rfl

theorem aux2673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2673 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2673 (by decide)]
  rfl

theorem aux2674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2674 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2674 (by decide)]
  rfl

theorem aux2675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2675 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532483) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2675 (by decide)]
  rfl

theorem aux2676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2676 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532483) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2676 (by decide)]
  rfl

theorem aux2677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2677 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2677 (by decide)]
  rfl

theorem aux2678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2678 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2678 (by decide)]
  rfl

theorem aux2679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2679 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2679 (by decide)]
  rfl

theorem aux2680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2680 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2680 (by decide)]
  rfl

theorem aux2681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2681 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2681 (by decide)]
  rfl

theorem aux2682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2682 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2682 (by decide)]
  rfl

theorem aux2683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2683 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532482) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2683 (by decide)]
  rfl

theorem aux2684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2684 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532482) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2684 (by decide)]
  rfl

theorem aux2685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2685 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2685 (by decide)]
  rfl

theorem aux2686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2686 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2686 (by decide)]
  rfl

theorem aux2687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2687 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2687 (by decide)]
  rfl

theorem aux2688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2688 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2688 (by decide)]
  rfl

theorem aux2689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2689 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2689 (by decide)]
  rfl

theorem aux2690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2690 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2690 (by decide)]
  rfl

theorem aux2691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2691 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532481) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2691 (by decide)]
  rfl

theorem aux2692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 2692 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 532481) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 2692 (by decide)]
  rfl

theorem aux3079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3079 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3079 (by decide)]
  rfl

theorem aux3080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3080 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3080 (by decide)]
  rfl

theorem aux3081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3081 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3081 (by decide)]
  rfl

theorem aux3082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3082 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3082 (by decide)]
  rfl

theorem aux3083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3083 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3083 (by decide)]
  rfl

theorem aux3084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3084 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3084 (by decide)]
  rfl

theorem aux3085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3085 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3085 (by decide)]
  rfl

theorem aux3086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3086 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3086 (by decide)]
  rfl

theorem aux3087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3087 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3087 (by decide)]
  rfl

theorem aux3088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3088 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3088 (by decide)]
  rfl

theorem aux3089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3089 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3089 (by decide)]
  rfl

theorem aux3090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3090 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3090 (by decide)]
  rfl

theorem aux3091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3091 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3091 (by decide)]
  rfl

theorem aux3092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3092 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3092 (by decide)]
  rfl

theorem aux3093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3093 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278534) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3093 (by decide)]
  rfl

theorem aux3094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3094 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278534) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3094 (by decide)]
  rfl

theorem aux3095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3095 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3095 (by decide)]
  rfl

theorem aux3096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3096 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3096 (by decide)]
  rfl

theorem aux3097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3097 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3097 (by decide)]
  rfl

theorem aux3098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3098 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3098 (by decide)]
  rfl

theorem aux3099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3099 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3099 (by decide)]
  rfl

theorem aux3100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3100 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3100 (by decide)]
  rfl

theorem aux3101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3101 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278533) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3101 (by decide)]
  rfl

theorem aux3102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3102 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278533) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3102 (by decide)]
  rfl

theorem aux3103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3103 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3103 (by decide)]
  rfl

theorem aux3104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3104 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3104 (by decide)]
  rfl

theorem aux3105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3105 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3105 (by decide)]
  rfl

theorem aux3106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3106 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3106 (by decide)]
  rfl

theorem aux3107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3107 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3107 (by decide)]
  rfl

theorem aux3108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3108 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3108 (by decide)]
  rfl

theorem aux3109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3109 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3109 (by decide)]
  rfl

theorem aux3110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3110 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3110 (by decide)]
  rfl

theorem aux3111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3111 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3111 (by decide)]
  rfl

theorem aux3112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3112 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3112 (by decide)]
  rfl

theorem aux3113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3113 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3113 (by decide)]
  rfl

theorem aux3114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3114 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3114 (by decide)]
  rfl

theorem aux3115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3115 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3115 (by decide)]
  rfl

theorem aux3116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3116 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3116 (by decide)]
  rfl

theorem aux3117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3117 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278531) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3117 (by decide)]
  rfl

theorem aux3118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3118 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278531) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3118 (by decide)]
  rfl

theorem aux3119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3119 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3119 (by decide)]
  rfl

theorem aux3120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3120 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3120 (by decide)]
  rfl

theorem aux3121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3121 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3121 (by decide)]
  rfl

theorem aux3122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3122 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3122 (by decide)]
  rfl

theorem aux3123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3123 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3123 (by decide)]
  rfl

theorem aux3124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3124 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3124 (by decide)]
  rfl

theorem aux3125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3125 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278530) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3125 (by decide)]
  rfl

theorem aux3126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3126 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278530) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3126 (by decide)]
  rfl

theorem aux3127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3127 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3127 (by decide)]
  rfl

theorem aux3128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3128 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3128 (by decide)]
  rfl

theorem aux3129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3129 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3129 (by decide)]
  rfl

theorem aux3130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3130 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3130 (by decide)]
  rfl

theorem aux3131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3131 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3131 (by decide)]
  rfl

theorem aux3132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3132 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3132 (by decide)]
  rfl

theorem aux3133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3133 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3133 (by decide)]
  rfl

theorem aux3134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3134 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3134 (by decide)]
  rfl

theorem aux3389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3389 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3389 (by decide)]
  rfl

theorem aux3391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3391 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3391 (by decide)]
  rfl

theorem aux3393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3393 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3393 (by decide)]
  rfl

theorem aux3395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3395 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3395 (by decide)]
  rfl

theorem aux3397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3397 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3397 (by decide)]
  rfl

theorem aux3399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3399 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3399 (by decide)]
  rfl

theorem aux3401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3401 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3401 (by decide)]
  rfl

theorem aux3403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3403 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3403 (by decide)]
  rfl

theorem aux3405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3405 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3405 (by decide)]
  rfl

theorem aux3407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3407 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3407 (by decide)]
  rfl

theorem aux3409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3409 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3409 (by decide)]
  rfl

theorem aux3411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3411 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3411 (by decide)]
  rfl

theorem aux3413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3413 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3413 (by decide)]
  rfl

theorem aux3415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3415 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3415 (by decide)]
  rfl

theorem aux3431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3431 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3431 (by decide)]
  rfl

theorem aux3433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3433 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3433 (by decide)]
  rfl

theorem aux3435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3435 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3435 (by decide)]
  rfl

theorem aux3437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3437 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3437 (by decide)]
  rfl

theorem aux3439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3439 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3439 (by decide)]
  rfl

theorem aux3441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3441 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3441 (by decide)]
  rfl

theorem aux3443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3443 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3443 (by decide)]
  rfl

theorem aux3445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3445 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3445 (by decide)]
  rfl

theorem aux3447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3447 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3447 (by decide)]
  rfl

theorem aux3449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3449 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3449 (by decide)]
  rfl

theorem aux3451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3451 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3451 (by decide)]
  rfl

theorem aux3453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3453 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3453 (by decide)]
  rfl

theorem aux3455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3455 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3455 (by decide)]
  rfl

theorem aux3457 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3457 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3457 (by decide)]
  rfl

theorem aux3473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3473 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3473 (by decide)]
  rfl

theorem aux3475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3475 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3475 (by decide)]
  rfl

theorem aux3477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3477 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3477 (by decide)]
  rfl

theorem aux3479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3479 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3479 (by decide)]
  rfl

theorem aux3481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3481 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3481 (by decide)]
  rfl

theorem aux3483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3483 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3483 (by decide)]
  rfl

theorem aux3489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3489 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3489 (by decide)]
  rfl

theorem aux3491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3491 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3491 (by decide)]
  rfl

theorem aux3493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3493 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3493 (by decide)]
  rfl

theorem aux3495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3495 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3495 (by decide)]
  rfl

theorem aux3515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3515 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3515 (by decide)]
  rfl

theorem aux3517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3517 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3517 (by decide)]
  rfl

theorem aux3519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3519 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3519 (by decide)]
  rfl

theorem aux3521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3521 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3521 (by decide)]
  rfl

theorem aux3523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3523 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3523 (by decide)]
  rfl

theorem aux3525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3525 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3525 (by decide)]
  rfl

theorem aux3527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3527 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3527 (by decide)]
  rfl

theorem aux3529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3529 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3529 (by decide)]
  rfl

theorem aux3531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3531 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3531 (by decide)]
  rfl

theorem aux3533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3533 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3533 (by decide)]
  rfl

theorem aux3535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3535 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3535 (by decide)]
  rfl

theorem aux3537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3537 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3537 (by decide)]
  rfl

theorem aux3539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3539 ↔ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3539 (by decide)]
  rfl

theorem aux3541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3541 ↔ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3541 (by decide)]
  rfl

theorem aux3557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3557 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3557 (by decide)]
  rfl

theorem aux3559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3559 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3559 (by decide)]
  rfl

theorem aux3561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3561 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3561 (by decide)]
  rfl

theorem aux3563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3563 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3563 (by decide)]
  rfl

theorem aux3565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3565 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3565 (by decide)]
  rfl

theorem aux3567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3567 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3567 (by decide)]
  rfl

theorem aux3571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3571 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3571 (by decide)]
  rfl

theorem aux3573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3573 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3573 (by decide)]
  rfl

theorem aux3575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3575 ↔ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3575 (by decide)]
  rfl

theorem aux3577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3577 ↔ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3577 (by decide)]
  rfl

theorem aux3595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3595 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3595 (by decide)]
  rfl

theorem aux3597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3597 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3597 (by decide)]
  rfl

theorem aux3599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3599 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3599 (by decide)]
  rfl

theorem aux3601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3601 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3601 (by decide)]
  rfl

theorem aux3603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3603 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3603 (by decide)]
  rfl

theorem aux3605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3605 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3605 (by decide)]
  rfl

theorem aux3609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3609 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3609 (by decide)]
  rfl

theorem aux3611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3611 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3611 (by decide)]
  rfl

theorem aux3613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3613 ↔ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3613 (by decide)]
  rfl

theorem aux3615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3615 ↔ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3615 (by decide)]
  rfl

theorem aux3977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3977 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3977 (by decide)]
  rfl

theorem aux3978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3978 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3978 (by decide)]
  rfl

theorem aux3979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3979 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3979 (by decide)]
  rfl

theorem aux3980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3980 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3980 (by decide)]
  rfl

theorem aux3981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3981 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3981 (by decide)]
  rfl

theorem aux3982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3982 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3982 (by decide)]
  rfl

theorem aux3983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3983 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3983 (by decide)]
  rfl

theorem aux3984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3984 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3984 (by decide)]
  rfl

theorem aux3985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3985 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3985 (by decide)]
  rfl

theorem aux3986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3986 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3986 (by decide)]
  rfl

theorem aux3987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3987 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3987 (by decide)]
  rfl

theorem aux3988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3988 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3988 (by decide)]
  rfl

theorem aux3989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3989 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3989 (by decide)]
  rfl

theorem aux3990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3990 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3990 (by decide)]
  rfl

theorem aux3991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3991 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3991 (by decide)]
  rfl

theorem aux3992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3992 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3992 (by decide)]
  rfl

theorem aux3993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3993 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3993 (by decide)]
  rfl

theorem aux3994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3994 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3994 (by decide)]
  rfl

theorem aux3995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3995 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3995 (by decide)]
  rfl

theorem aux3996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3996 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3996 (by decide)]
  rfl

theorem aux3997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3997 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3997 (by decide)]
  rfl

theorem aux3998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3998 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3998 (by decide)]
  rfl

theorem aux3999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 3999 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 3999 (by decide)]
  rfl

theorem aux4000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4000 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4000 (by decide)]
  rfl

theorem aux4001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4001 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4001 (by decide)]
  rfl

theorem aux4002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4002 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4002 (by decide)]
  rfl

theorem aux4003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4003 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4003 (by decide)]
  rfl

theorem aux4004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4004 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4004 (by decide)]
  rfl

theorem aux4005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4005 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4005 (by decide)]
  rfl

theorem aux4006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4006 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4006 (by decide)]
  rfl

theorem aux4007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4007 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4007 (by decide)]
  rfl

theorem aux4008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4008 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4008 (by decide)]
  rfl

theorem aux4009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4009 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4009 (by decide)]
  rfl

theorem aux4010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4010 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4010 (by decide)]
  rfl

theorem aux4011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4011 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4011 (by decide)]
  rfl

theorem aux4012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4012 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4012 (by decide)]
  rfl

theorem aux4013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4013 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4013 (by decide)]
  rfl

theorem aux4014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4014 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4014 (by decide)]
  rfl

theorem aux4015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4015 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4015 (by decide)]
  rfl

theorem aux4016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4016 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4016 (by decide)]
  rfl

theorem aux4017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4017 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4017 (by decide)]
  rfl

theorem aux4018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4018 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4018 (by decide)]
  rfl

theorem aux4019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4019 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4019 (by decide)]
  rfl

theorem aux4020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4020 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4020 (by decide)]
  rfl

theorem aux4021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4021 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4021 (by decide)]
  rfl

theorem aux4022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4022 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4022 (by decide)]
  rfl

theorem aux4023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4023 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4023 (by decide)]
  rfl

theorem aux4024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4024 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4024 (by decide)]
  rfl

theorem aux4025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4025 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4025 (by decide)]
  rfl

theorem aux4026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4026 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4026 (by decide)]
  rfl

theorem aux4027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4027 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4027 (by decide)]
  rfl

theorem aux4028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4028 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4028 (by decide)]
  rfl

theorem aux4029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4029 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4029 (by decide)]
  rfl

theorem aux4030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4030 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4030 (by decide)]
  rfl

theorem aux4031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4031 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4031 (by decide)]
  rfl

theorem aux4032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4032 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4032 (by decide)]
  rfl

theorem aux4033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4033 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4033 (by decide)]
  rfl

theorem aux4034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4034 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4034 (by decide)]
  rfl

theorem aux4035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4035 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4035 (by decide)]
  rfl

theorem aux4036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4036 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4036 (by decide)]
  rfl

theorem aux4037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4037 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4037 (by decide)]
  rfl

theorem aux4038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4038 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4038 (by decide)]
  rfl

theorem aux4039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4039 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4039 (by decide)]
  rfl

theorem aux4040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4040 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4040 (by decide)]
  rfl

theorem aux4041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4041 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4041 (by decide)]
  rfl

theorem aux4042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4042 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4042 (by decide)]
  rfl

theorem aux4043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4043 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4043 (by decide)]
  rfl

theorem aux4044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4044 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4044 (by decide)]
  rfl

theorem aux4045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4045 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4045 (by decide)]
  rfl

theorem aux4046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4046 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4046 (by decide)]
  rfl

theorem aux4047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4047 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4047 (by decide)]
  rfl

theorem aux4048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4048 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4048 (by decide)]
  rfl

theorem aux4049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4049 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4049 (by decide)]
  rfl

theorem aux4050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4050 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4050 (by decide)]
  rfl

theorem aux4051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4051 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4051 (by decide)]
  rfl

theorem aux4052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4052 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4052 (by decide)]
  rfl

theorem aux4053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4053 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4053 (by decide)]
  rfl

theorem aux4054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4054 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4054 (by decide)]
  rfl

theorem aux4055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4055 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4055 (by decide)]
  rfl

theorem aux4056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4056 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4056 (by decide)]
  rfl

theorem aux4057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4057 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4057 (by decide)]
  rfl

theorem aux4058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4058 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4058 (by decide)]
  rfl

theorem aux4059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4059 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4059 (by decide)]
  rfl

theorem aux4060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4060 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4060 (by decide)]
  rfl

theorem aux4061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4061 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4061 (by decide)]
  rfl

theorem aux4062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4062 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4062 (by decide)]
  rfl

theorem aux4063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4063 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4063 (by decide)]
  rfl

theorem aux4064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4064 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4064 (by decide)]
  rfl

theorem aux4065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4065 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4065 (by decide)]
  rfl

theorem aux4066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4066 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4066 (by decide)]
  rfl

theorem aux4067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4067 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4067 (by decide)]
  rfl

theorem aux4068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4068 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4068 (by decide)]
  rfl

theorem aux4069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4069 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4069 (by decide)]
  rfl

theorem aux4070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4070 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4070 (by decide)]
  rfl

theorem aux4071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4071 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4071 (by decide)]
  rfl

theorem aux4072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4072 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4072 (by decide)]
  rfl

theorem aux4073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4073 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4073 (by decide)]
  rfl

theorem aux4074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4074 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4074 (by decide)]
  rfl

theorem aux4075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4075 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4075 (by decide)]
  rfl

theorem aux4076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4076 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4076 (by decide)]
  rfl

theorem aux4077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4077 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4077 (by decide)]
  rfl

theorem aux4078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4078 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4078 (by decide)]
  rfl

theorem aux4079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4079 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4079 (by decide)]
  rfl

theorem aux4080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4080 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4080 (by decide)]
  rfl

theorem aux4081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4081 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4081 (by decide)]
  rfl

theorem aux4082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4082 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4082 (by decide)]
  rfl

theorem aux4083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4083 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4083 (by decide)]
  rfl

theorem aux4084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4084 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4084 (by decide)]
  rfl

theorem aux4085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4085 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4085 (by decide)]
  rfl

theorem aux4086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4086 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4086 (by decide)]
  rfl

theorem aux4087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4087 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4087 (by decide)]
  rfl

theorem aux4088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4088 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4088 (by decide)]
  rfl

theorem aux4089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4089 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278534) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4089 (by decide)]
  rfl

theorem aux4090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4090 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278534) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4090 (by decide)]
  rfl

theorem aux4091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4091 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4091 (by decide)]
  rfl

theorem aux4092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4092 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4092 (by decide)]
  rfl

theorem aux4093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4093 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4093 (by decide)]
  rfl

theorem aux4094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4094 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4094 (by decide)]
  rfl

theorem aux4095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4095 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4095 (by decide)]
  rfl

theorem aux4096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4096 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4096 (by decide)]
  rfl

theorem aux4097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4097 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278533) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4097 (by decide)]
  rfl

theorem aux4098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4098 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278533) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4098 (by decide)]
  rfl

theorem aux4099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4099 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4099 (by decide)]
  rfl

theorem aux4100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4100 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4100 (by decide)]
  rfl

theorem aux4101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4101 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4101 (by decide)]
  rfl

theorem aux4102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4102 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4102 (by decide)]
  rfl

theorem aux4103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4103 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4103 (by decide)]
  rfl

theorem aux4104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4104 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4104 (by decide)]
  rfl

theorem aux4105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4105 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4105 (by decide)]
  rfl

theorem aux4106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4106 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4106 (by decide)]
  rfl

theorem aux4107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4107 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4107 (by decide)]
  rfl

theorem aux4108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4108 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4108 (by decide)]
  rfl

theorem aux4109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4109 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4109 (by decide)]
  rfl

theorem aux4110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4110 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4110 (by decide)]
  rfl

theorem aux4111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4111 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4111 (by decide)]
  rfl

theorem aux4112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4112 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4112 (by decide)]
  rfl

theorem aux4113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4113 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278531) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4113 (by decide)]
  rfl

theorem aux4114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4114 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278531) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4114 (by decide)]
  rfl

theorem aux4115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4115 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4115 (by decide)]
  rfl

theorem aux4116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4116 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4116 (by decide)]
  rfl

theorem aux4117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4117 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4117 (by decide)]
  rfl

theorem aux4118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4118 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4118 (by decide)]
  rfl

theorem aux4119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4119 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4119 (by decide)]
  rfl

theorem aux4120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4120 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4120 (by decide)]
  rfl

theorem aux4121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4121 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278530) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4121 (by decide)]
  rfl

theorem aux4122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4122 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278530) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4122 (by decide)]
  rfl

theorem aux4123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4123 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4123 (by decide)]
  rfl

theorem aux4124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4124 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4124 (by decide)]
  rfl

theorem aux4125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4125 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4125 (by decide)]
  rfl

theorem aux4126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4126 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4126 (by decide)]
  rfl

theorem aux4127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4127 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4127 (by decide)]
  rfl

theorem aux4128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4128 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4128 (by decide)]
  rfl

theorem aux4129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4129 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4129 (by decide)]
  rfl

theorem aux4130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4130 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4130 (by decide)]
  rfl

theorem aux4259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4259 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4259 (by decide)]
  rfl

theorem aux4260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4260 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4260 (by decide)]
  rfl

theorem aux4261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4261 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4261 (by decide)]
  rfl

theorem aux4262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4262 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4262 (by decide)]
  rfl

theorem aux4263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4263 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4263 (by decide)]
  rfl

theorem aux4264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4264 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4264 (by decide)]
  rfl

theorem aux4265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4265 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4265 (by decide)]
  rfl

theorem aux4266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4266 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4266 (by decide)]
  rfl

theorem aux4267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4267 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4267 (by decide)]
  rfl

theorem aux4268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4268 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4268 (by decide)]
  rfl

theorem aux4269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4269 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4269 (by decide)]
  rfl

theorem aux4270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4270 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4270 (by decide)]
  rfl

theorem aux4271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4271 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4271 (by decide)]
  rfl

theorem aux4272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4272 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4272 (by decide)]
  rfl

theorem aux4273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4273 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4273 (by decide)]
  rfl

theorem aux4274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4274 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4274 (by decide)]
  rfl

theorem aux4275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4275 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4275 (by decide)]
  rfl

theorem aux4276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4276 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4276 (by decide)]
  rfl

theorem aux4277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4277 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4277 (by decide)]
  rfl

theorem aux4278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4278 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4278 (by decide)]
  rfl

theorem aux4279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4279 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4279 (by decide)]
  rfl

theorem aux4280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4280 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4280 (by decide)]
  rfl

theorem aux4281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4281 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4281 (by decide)]
  rfl

theorem aux4282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4282 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4282 (by decide)]
  rfl

theorem aux4283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4283 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4283 (by decide)]
  rfl

theorem aux4284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4284 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4284 (by decide)]
  rfl

theorem aux4285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4285 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4285 (by decide)]
  rfl

theorem aux4286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4286 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4286 (by decide)]
  rfl

theorem aux4287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4287 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4287 (by decide)]
  rfl

theorem aux4288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4288 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4288 (by decide)]
  rfl

theorem aux4289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4289 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4289 (by decide)]
  rfl

theorem aux4290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4290 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4290 (by decide)]
  rfl

theorem aux4291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4291 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4291 (by decide)]
  rfl

theorem aux4292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4292 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4292 (by decide)]
  rfl

theorem aux4293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4293 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4293 (by decide)]
  rfl

theorem aux4294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4294 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4294 (by decide)]
  rfl

theorem aux4295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4295 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4295 (by decide)]
  rfl

theorem aux4296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4296 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4296 (by decide)]
  rfl

theorem aux4297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4297 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4297 (by decide)]
  rfl

theorem aux4298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4298 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4298 (by decide)]
  rfl

theorem aux4299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4299 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4299 (by decide)]
  rfl

theorem aux4300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4300 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4300 (by decide)]
  rfl

theorem aux4301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4301 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4301 (by decide)]
  rfl

theorem aux4302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4302 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4302 (by decide)]
  rfl

theorem aux4303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4303 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4303 (by decide)]
  rfl

theorem aux4304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4304 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4304 (by decide)]
  rfl

theorem aux4305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4305 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4305 (by decide)]
  rfl

theorem aux4306 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4306 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4306 (by decide)]
  rfl

theorem aux4307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4307 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4307 (by decide)]
  rfl

theorem aux4308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4308 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4308 (by decide)]
  rfl

theorem aux4309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4309 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4309 (by decide)]
  rfl

theorem aux4310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4310 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4310 (by decide)]
  rfl

theorem aux4311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4311 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4311 (by decide)]
  rfl

theorem aux4312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4312 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4312 (by decide)]
  rfl

theorem aux4313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4313 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4313 (by decide)]
  rfl

theorem aux4314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4314 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4314 (by decide)]
  rfl

theorem aux4315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4315 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4315 (by decide)]
  rfl

theorem aux4316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4316 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4316 (by decide)]
  rfl

theorem aux4317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4317 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4317 (by decide)]
  rfl

theorem aux4318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4318 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4318 (by decide)]
  rfl

theorem aux4319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4319 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4319 (by decide)]
  rfl

theorem aux4320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4320 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4320 (by decide)]
  rfl

theorem aux4321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4321 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4321 (by decide)]
  rfl

theorem aux4322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4322 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4322 (by decide)]
  rfl

theorem aux4323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4323 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4323 (by decide)]
  rfl

theorem aux4324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4324 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4324 (by decide)]
  rfl

theorem aux4325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4325 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4325 (by decide)]
  rfl

theorem aux4326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4326 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4326 (by decide)]
  rfl

theorem aux4327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4327 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4327 (by decide)]
  rfl

theorem aux4328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4328 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4328 (by decide)]
  rfl

theorem aux4329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4329 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4329 (by decide)]
  rfl

theorem aux4330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4330 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t A (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4330 (by decide)]
  rfl

theorem aux4331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4331 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4331 (by decide)]
  rfl

theorem aux4332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4332 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4332 (by decide)]
  rfl

theorem aux4333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4333 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4333 (by decide)]
  rfl

theorem aux4334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4334 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4334 (by decide)]
  rfl

theorem aux4335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4335 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4335 (by decide)]
  rfl

theorem aux4336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4336 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4336 (by decide)]
  rfl

theorem aux4337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4337 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4337 (by decide)]
  rfl

theorem aux4338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4338 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4338 (by decide)]
  rfl

theorem aux4339 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4339 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4339 (by decide)]
  rfl

theorem aux4340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4340 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4340 (by decide)]
  rfl

theorem aux4341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4341 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4341 (by decide)]
  rfl

theorem aux4342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4342 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4342 (by decide)]
  rfl

theorem aux4343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4343 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4343 (by decide)]
  rfl

theorem aux4344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4344 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4344 (by decide)]
  rfl

theorem aux4345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4345 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4345 (by decide)]
  rfl

theorem aux4346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4346 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4346 (by decide)]
  rfl

theorem aux4347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4347 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4347 (by decide)]
  rfl

theorem aux4348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4348 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4348 (by decide)]
  rfl

theorem aux4349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4349 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4349 (by decide)]
  rfl

theorem aux4350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4350 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4350 (by decide)]
  rfl

theorem aux4351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4351 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4351 (by decide)]
  rfl

theorem aux4352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4352 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4352 (by decide)]
  rfl

theorem aux4353 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4353 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4353 (by decide)]
  rfl

theorem aux4354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4354 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4354 (by decide)]
  rfl

theorem aux4355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4355 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4355 (by decide)]
  rfl

theorem aux4356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4356 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4356 (by decide)]
  rfl

theorem aux4357 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4357 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4357 (by decide)]
  rfl

theorem aux4358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4358 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4358 (by decide)]
  rfl

theorem aux4359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4359 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4359 (by decide)]
  rfl

theorem aux4360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4360 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4360 (by decide)]
  rfl

theorem aux4361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4361 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4361 (by decide)]
  rfl

theorem aux4362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4362 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4362 (by decide)]
  rfl

theorem aux4363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4363 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4363 (by decide)]
  rfl

theorem aux4364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4364 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4364 (by decide)]
  rfl

theorem aux4365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4365 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4365 (by decide)]
  rfl

theorem aux4366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4366 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4366 (by decide)]
  rfl

theorem aux4367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4367 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4367 (by decide)]
  rfl

theorem aux4368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4368 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4368 (by decide)]
  rfl

theorem aux4369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4369 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4369 (by decide)]
  rfl

theorem aux4370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4370 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4370 (by decide)]
  rfl

theorem aux4371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4371 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4371 (by decide)]
  rfl

theorem aux4372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4372 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4372 (by decide)]
  rfl

theorem aux4373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4373 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4373 (by decide)]
  rfl

theorem aux4374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4374 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4374 (by decide)]
  rfl

theorem aux4375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4375 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4375 (by decide)]
  rfl

theorem aux4376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4376 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4376 (by decide)]
  rfl

theorem aux4377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4377 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4377 (by decide)]
  rfl

theorem aux4378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4378 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4378 (by decide)]
  rfl

theorem aux4379 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4379 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4379 (by decide)]
  rfl

theorem aux4380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4380 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4380 (by decide)]
  rfl

theorem aux4381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4381 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4381 (by decide)]
  rfl

theorem aux4382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4382 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4382 (by decide)]
  rfl

theorem aux4383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4383 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4383 (by decide)]
  rfl

theorem aux4384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4384 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4384 (by decide)]
  rfl

theorem aux4385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4385 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4385 (by decide)]
  rfl

theorem aux4386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4386 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4386 (by decide)]
  rfl

theorem aux4387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4387 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4387 (by decide)]
  rfl

theorem aux4388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4388 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4388 (by decide)]
  rfl

theorem aux4389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4389 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4389 (by decide)]
  rfl

theorem aux4390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4390 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4390 (by decide)]
  rfl

theorem aux4391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4391 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4391 (by decide)]
  rfl

theorem aux4392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4392 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4392 (by decide)]
  rfl

theorem aux4393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4393 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4393 (by decide)]
  rfl

theorem aux4394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4394 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4394 (by decide)]
  rfl

theorem aux4395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4395 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4395 (by decide)]
  rfl

theorem aux4396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4396 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4396 (by decide)]
  rfl

theorem aux4397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4397 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4397 (by decide)]
  rfl

theorem aux4398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4398 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4398 (by decide)]
  rfl

theorem aux4399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4399 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4399 (by decide)]
  rfl

theorem aux4400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4400 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4400 (by decide)]
  rfl

theorem aux4401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4401 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4401 (by decide)]
  rfl

theorem aux4402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4402 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4402 (by decide)]
  rfl

theorem aux4403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4403 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4403 (by decide)]
  rfl

theorem aux4404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4404 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4404 (by decide)]
  rfl

theorem aux4405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4405 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4405 (by decide)]
  rfl

theorem aux4406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4406 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4406 (by decide)]
  rfl

theorem aux4407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4407 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4407 (by decide)]
  rfl

theorem aux4408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4408 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4408 (by decide)]
  rfl

theorem aux4409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4409 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4409 (by decide)]
  rfl

theorem aux4410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4410 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4410 (by decide)]
  rfl

theorem aux4411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4411 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4411 (by decide)]
  rfl

theorem aux4412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4412 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4412 (by decide)]
  rfl

theorem aux4413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4413 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4413 (by decide)]
  rfl

theorem aux4414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4414 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4414 (by decide)]
  rfl

theorem aux4415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4415 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4415 (by decide)]
  rfl

theorem aux4416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4416 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4416 (by decide)]
  rfl

theorem aux4417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4417 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4417 (by decide)]
  rfl

theorem aux4418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4418 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4418 (by decide)]
  rfl

theorem aux4419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4419 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4419 (by decide)]
  rfl

theorem aux4420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4420 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4420 (by decide)]
  rfl

theorem aux4421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4421 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4421 (by decide)]
  rfl

theorem aux4422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4422 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4422 (by decide)]
  rfl

theorem aux4423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4423 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4423 (by decide)]
  rfl

theorem aux4424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4424 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4424 (by decide)]
  rfl

theorem aux4425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4425 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4425 (by decide)]
  rfl

theorem aux4426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4426 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4426 (by decide)]
  rfl

theorem aux4427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4427 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4427 (by decide)]
  rfl

theorem aux4428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4428 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4428 (by decide)]
  rfl

theorem aux4429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4429 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4429 (by decide)]
  rfl

theorem aux4430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4430 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4430 (by decide)]
  rfl

theorem aux4431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4431 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4431 (by decide)]
  rfl

theorem aux4432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4432 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4432 (by decide)]
  rfl

theorem aux4433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4433 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4433 (by decide)]
  rfl

theorem aux4434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4434 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4434 (by decide)]
  rfl

theorem aux4435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4435 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4435 (by decide)]
  rfl

theorem aux4436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4436 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4436 (by decide)]
  rfl

theorem aux4437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4437 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4437 (by decide)]
  rfl

theorem aux4438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4438 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4438 (by decide)]
  rfl

theorem aux4439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4439 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4439 (by decide)]
  rfl

theorem aux4440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4440 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4440 (by decide)]
  rfl

theorem aux4441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4441 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4441 (by decide)]
  rfl

theorem aux4442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4442 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4442 (by decide)]
  rfl

theorem aux4443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4443 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4443 (by decide)]
  rfl

theorem aux4444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4444 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4444 (by decide)]
  rfl

theorem aux4445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4445 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4445 (by decide)]
  rfl

theorem aux4446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4446 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4446 (by decide)]
  rfl

theorem aux4447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4447 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4447 (by decide)]
  rfl

theorem aux4448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4448 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4448 (by decide)]
  rfl

theorem aux4449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4449 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4449 (by decide)]
  rfl

theorem aux4450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4450 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4450 (by decide)]
  rfl

theorem aux4451 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4451 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4451 (by decide)]
  rfl

theorem aux4452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4452 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4452 (by decide)]
  rfl

theorem aux4453 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4453 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4453 (by decide)]
  rfl

theorem aux4454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4454 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_4 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4454 (by decide)]
  rfl

theorem aux4508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4508 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4508 (by decide)]
  rfl

theorem aux4510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4510 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4510 (by decide)]
  rfl

theorem aux4512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4512 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4512 (by decide)]
  rfl

theorem aux4514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4514 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4514 (by decide)]
  rfl

theorem aux4516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4516 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4516 (by decide)]
  rfl

theorem aux4518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4518 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4518 (by decide)]
  rfl

theorem aux4520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4520 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4520 (by decide)]
  rfl

theorem aux4522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4522 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4522 (by decide)]
  rfl

theorem aux4524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4524 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4524 (by decide)]
  rfl

theorem aux4526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4526 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4526 (by decide)]
  rfl

theorem aux4528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4528 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4528 (by decide)]
  rfl

theorem aux4530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4530 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4530 (by decide)]
  rfl

theorem aux4532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4532 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4532 (by decide)]
  rfl

theorem aux4534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4534 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4534 (by decide)]
  rfl

theorem aux4536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4536 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4536 (by decide)]
  rfl

theorem aux4538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4538 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4538 (by decide)]
  rfl

theorem aux4540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4540 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4540 (by decide)]
  rfl

theorem aux4542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4542 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4542 (by decide)]
  rfl

theorem aux4544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4544 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4544 (by decide)]
  rfl

theorem aux4546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4546 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4546 (by decide)]
  rfl

theorem aux4548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4548 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4548 (by decide)]
  rfl

theorem aux4550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4550 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4550 (by decide)]
  rfl

theorem aux4552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4552 (by decide)]
  rfl

theorem aux4554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4554 (by decide)]
  rfl

theorem aux4556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4556 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4556 (by decide)]
  rfl

theorem aux4558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4558 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4558 (by decide)]
  rfl

theorem aux4560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4560 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4560 (by decide)]
  rfl

theorem aux4562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4562 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4562 (by decide)]
  rfl

theorem aux4564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4564 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4564 (by decide)]
  rfl

theorem aux4566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4566 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4566 (by decide)]
  rfl

theorem aux4568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4568 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4568 (by decide)]
  rfl

theorem aux4570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4570 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4570 (by decide)]
  rfl

theorem aux4572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4572 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4572 (by decide)]
  rfl

theorem aux4574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4574 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4574 (by decide)]
  rfl

theorem aux4576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4576 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4576 (by decide)]
  rfl

theorem aux4578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4578 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4578 (by decide)]
  rfl

theorem aux4580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4580 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4580 (by decide)]
  rfl

theorem aux4582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4582 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4582 (by decide)]
  rfl

theorem aux4584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4584 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4584 (by decide)]
  rfl

theorem aux4586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4586 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4586 (by decide)]
  rfl

theorem aux4588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4588 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4588 (by decide)]
  rfl

theorem aux4590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4590 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4590 (by decide)]
  rfl

theorem aux4592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4592 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4592 (by decide)]
  rfl

theorem aux4594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4594 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4594 (by decide)]
  rfl

theorem aux4596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4596 (by decide)]
  rfl

theorem aux4598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4598 (by decide)]
  rfl

theorem aux4600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4600 (by decide)]
  rfl

theorem aux4602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4602 (by decide)]
  rfl

theorem aux4604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_5 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4604 (by decide)]
  rfl

theorem aux4647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4647 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4647 (by decide)]
  rfl

theorem aux4648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4648 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4648 (by decide)]
  rfl

theorem aux4649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4649 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4649 (by decide)]
  rfl

theorem aux4650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4650 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4650 (by decide)]
  rfl

theorem aux4651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4651 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4651 (by decide)]
  rfl

theorem aux4652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4652 (by decide)]
  rfl

theorem aux4653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4653 (by decide)]
  rfl

theorem aux4654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4654 (by decide)]
  rfl

theorem aux4655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4655 (by decide)]
  rfl

theorem aux4656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4656 (by decide)]
  rfl

theorem aux4657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4657 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4657 (by decide)]
  rfl

theorem aux4658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4658 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4658 (by decide)]
  rfl

theorem aux4659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4659 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4659 (by decide)]
  rfl

theorem aux4660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4660 (by decide)]
  rfl

theorem aux4661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4661 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278534) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4661 (by decide)]
  rfl

theorem aux4662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4662 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278534) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278534) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4662 (by decide)]
  rfl

theorem aux4663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4663 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4663 (by decide)]
  rfl

theorem aux4664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4664 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4664 (by decide)]
  rfl

theorem aux4665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4665 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4665 (by decide)]
  rfl

theorem aux4666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4666 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4666 (by decide)]
  rfl

theorem aux4667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4667 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4667 (by decide)]
  rfl

theorem aux4668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4668 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4668 (by decide)]
  rfl

theorem aux4669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4669 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278533) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4669 (by decide)]
  rfl

theorem aux4670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4670 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278533) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278533) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4670 (by decide)]
  rfl

theorem aux4671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4671 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4671 (by decide)]
  rfl

theorem aux4672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4672 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4672 (by decide)]
  rfl

theorem aux4673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4673 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4673 (by decide)]
  rfl

theorem aux4674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4674 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4674 (by decide)]
  rfl

theorem aux4675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4675 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4675 (by decide)]
  rfl

theorem aux4676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4676 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4676 (by decide)]
  rfl

theorem aux4677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4677 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4677 (by decide)]
  rfl

theorem aux4678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4678 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278532) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278532) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4678 (by decide)]
  rfl

theorem aux4679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4679 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4679 (by decide)]
  rfl

theorem aux4680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4680 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4680 (by decide)]
  rfl

theorem aux4681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4681 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4681 (by decide)]
  rfl

theorem aux4682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4682 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4682 (by decide)]
  rfl

theorem aux4683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4683 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4683 (by decide)]
  rfl

theorem aux4684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4684 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4684 (by decide)]
  rfl

theorem aux4685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4685 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278531) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4685 (by decide)]
  rfl

theorem aux4686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4686 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278531) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278531) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4686 (by decide)]
  rfl

theorem aux4687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4687 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4687 (by decide)]
  rfl

theorem aux4688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4688 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4688 (by decide)]
  rfl

theorem aux4689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4689 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4689 (by decide)]
  rfl

theorem aux4690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4690 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4690 (by decide)]
  rfl

theorem aux4691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4691 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4691 (by decide)]
  rfl

theorem aux4692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4692 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4692 (by decide)]
  rfl

theorem aux4693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4693 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278530) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4693 (by decide)]
  rfl

theorem aux4694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4694 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278530) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278530) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4694 (by decide)]
  rfl

theorem aux4695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4695 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4695 (by decide)]
  rfl

theorem aux4696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4696 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4696 (by decide)]
  rfl

theorem aux4697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4697 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4697 (by decide)]
  rfl

theorem aux4698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4698 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4698 (by decide)]
  rfl

theorem aux4699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4699 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4699 (by decide)]
  rfl

theorem aux4700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4700 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4700 (by decide)]
  rfl

theorem aux4701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4701 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t B (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4701 (by decide)]
  rfl

theorem aux4702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4702 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 1]) pair_2 (PairedIndex.edgeSet 278529) ∧ Paired.Projects G t A (PairedIndex.edgeSet 278529) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4702 (by decide)]
  rfl

theorem aux4789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4789 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4789 (by decide)]
  rfl

theorem aux4790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4790 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4790 (by decide)]
  rfl

theorem aux4791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4791 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4791 (by decide)]
  rfl

theorem aux4792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4792 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4792 (by decide)]
  rfl

theorem aux4793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4793 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4793 (by decide)]
  rfl

theorem aux4794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4794 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4794 (by decide)]
  rfl

theorem aux4795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4795 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4795 (by decide)]
  rfl

theorem aux4796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4796 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4796 (by decide)]
  rfl

theorem aux4797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4797 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4797 (by decide)]
  rfl

theorem aux4798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4798 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4798 (by decide)]
  rfl

theorem aux4799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4799 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4799 (by decide)]
  rfl

theorem aux4800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4800 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4800 (by decide)]
  rfl

theorem aux4801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4801 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4801 (by decide)]
  rfl

theorem aux4802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4802 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4802 (by decide)]
  rfl

theorem aux4803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4803 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4803 (by decide)]
  rfl

theorem aux4804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4804 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4804 (by decide)]
  rfl

theorem aux4805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4805 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4805 (by decide)]
  rfl

theorem aux4806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4806 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4806 (by decide)]
  rfl

theorem aux4807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4807 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4807 (by decide)]
  rfl

theorem aux4808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4808 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4808 (by decide)]
  rfl

theorem aux4809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4809 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4809 (by decide)]
  rfl

theorem aux4810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4810 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4810 (by decide)]
  rfl

theorem aux4811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4811 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4811 (by decide)]
  rfl

theorem aux4812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4812 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4812 (by decide)]
  rfl

theorem aux4813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4813 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4813 (by decide)]
  rfl

theorem aux4814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4814 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4814 (by decide)]
  rfl

theorem aux4815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4815 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4815 (by decide)]
  rfl

theorem aux4816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4816 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4816 (by decide)]
  rfl

theorem aux4817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4817 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4817 (by decide)]
  rfl

theorem aux4818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4818 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4818 (by decide)]
  rfl

theorem aux4819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4819 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4819 (by decide)]
  rfl

theorem aux4820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4820 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4820 (by decide)]
  rfl

theorem aux4821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4821 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4821 (by decide)]
  rfl

theorem aux4822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4822 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4822 (by decide)]
  rfl

theorem aux4823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4823 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4823 (by decide)]
  rfl

theorem aux4824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4824 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4824 (by decide)]
  rfl

theorem aux4825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4825 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4825 (by decide)]
  rfl

theorem aux4826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4826 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4826 (by decide)]
  rfl

theorem aux4827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4827 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4827 (by decide)]
  rfl

theorem aux4828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4828 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4828 (by decide)]
  rfl

theorem aux4829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4829 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4829 (by decide)]
  rfl

theorem aux4830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4830 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4830 (by decide)]
  rfl

theorem aux4831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4831 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4831 (by decide)]
  rfl

theorem aux4832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4832 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4832 (by decide)]
  rfl

theorem aux4833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4833 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4833 (by decide)]
  rfl

theorem aux4834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4834 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4834 (by decide)]
  rfl

theorem aux4835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4835 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4835 (by decide)]
  rfl

theorem aux4836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4836 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4836 (by decide)]
  rfl

theorem aux4837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4837 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4837 (by decide)]
  rfl

theorem aux4838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4838 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4838 (by decide)]
  rfl

theorem aux4839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4839 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4839 (by decide)]
  rfl

theorem aux4840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4840 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4840 (by decide)]
  rfl

theorem aux4841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4841 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4841 (by decide)]
  rfl

theorem aux4842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4842 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4842 (by decide)]
  rfl

theorem aux4843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4843 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4843 (by decide)]
  rfl

theorem aux4844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4844 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4844 (by decide)]
  rfl

theorem aux4845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4845 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4845 (by decide)]
  rfl

theorem aux4846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4846 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4846 (by decide)]
  rfl

theorem aux4847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4847 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4847 (by decide)]
  rfl

theorem aux4848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4848 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4848 (by decide)]
  rfl

theorem aux4849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4849 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4849 (by decide)]
  rfl

theorem aux4850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4850 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4850 (by decide)]
  rfl

theorem aux4851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4851 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4851 (by decide)]
  rfl

theorem aux4852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4852 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4852 (by decide)]
  rfl

theorem aux4853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4853 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4853 (by decide)]
  rfl

theorem aux4854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4854 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4854 (by decide)]
  rfl

theorem aux4855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4855 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4855 (by decide)]
  rfl

theorem aux4856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4856 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4856 (by decide)]
  rfl

theorem aux4857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4857 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4857 (by decide)]
  rfl

theorem aux4858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4858 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4858 (by decide)]
  rfl

theorem aux4859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4859 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4859 (by decide)]
  rfl

theorem aux4860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4860 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4860 (by decide)]
  rfl

theorem aux4861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4861 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4861 (by decide)]
  rfl

theorem aux4862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4862 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4862 (by decide)]
  rfl

theorem aux4863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4863 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4863 (by decide)]
  rfl

theorem aux4864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4864 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4864 (by decide)]
  rfl

theorem aux4865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4865 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4865 (by decide)]
  rfl

theorem aux4866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4866 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4866 (by decide)]
  rfl

theorem aux4867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4867 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4867 (by decide)]
  rfl

theorem aux4868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4868 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4868 (by decide)]
  rfl

theorem aux4869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4869 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4869 (by decide)]
  rfl

theorem aux4870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4870 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4870 (by decide)]
  rfl

theorem aux4871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4871 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4871 (by decide)]
  rfl

theorem aux4872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4872 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4872 (by decide)]
  rfl

theorem aux4873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4873 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4873 (by decide)]
  rfl

theorem aux4874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4874 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4874 (by decide)]
  rfl

theorem aux4875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4875 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4875 (by decide)]
  rfl

theorem aux4876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4876 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4876 (by decide)]
  rfl

theorem aux4877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4877 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4877 (by decide)]
  rfl

theorem aux4878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4878 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4878 (by decide)]
  rfl

theorem aux4879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4879 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4879 (by decide)]
  rfl

theorem aux4880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4880 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4880 (by decide)]
  rfl

theorem aux4881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4881 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4881 (by decide)]
  rfl

theorem aux4882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4882 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4882 (by decide)]
  rfl

theorem aux4883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4883 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4883 (by decide)]
  rfl

theorem aux4884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4884 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4884 (by decide)]
  rfl

theorem aux4885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4885 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4885 (by decide)]
  rfl

theorem aux4886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4886 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4886 (by decide)]
  rfl

theorem aux4887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4887 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4887 (by decide)]
  rfl

theorem aux4888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4888 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4888 (by decide)]
  rfl

theorem aux4889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4889 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4889 (by decide)]
  rfl

theorem aux4890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4890 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4890 (by decide)]
  rfl

theorem aux4891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4891 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4891 (by decide)]
  rfl

theorem aux4892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4892 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4892 (by decide)]
  rfl

theorem aux4893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4893 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4893 (by decide)]
  rfl

theorem aux4894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4894 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4894 (by decide)]
  rfl

theorem aux4895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4895 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4895 (by decide)]
  rfl

theorem aux4896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4896 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4896 (by decide)]
  rfl

theorem aux4897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4897 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4897 (by decide)]
  rfl

theorem aux4898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4898 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4898 (by decide)]
  rfl

theorem aux4899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4899 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4899 (by decide)]
  rfl

theorem aux4900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4900 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4900 (by decide)]
  rfl

theorem aux4901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4901 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4901 (by decide)]
  rfl

theorem aux4902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4902 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4902 (by decide)]
  rfl

theorem aux4903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4903 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4903 (by decide)]
  rfl

theorem aux4904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4904 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4904 (by decide)]
  rfl

theorem aux4905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4905 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4905 (by decide)]
  rfl

theorem aux4906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4906 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4906 (by decide)]
  rfl

theorem aux4907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4907 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4907 (by decide)]
  rfl

theorem aux4908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4908 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4908 (by decide)]
  rfl

theorem aux4909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4909 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4909 (by decide)]
  rfl

theorem aux4910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4910 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4910 (by decide)]
  rfl

theorem aux4911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4911 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4911 (by decide)]
  rfl

theorem aux4912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4912 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4912 (by decide)]
  rfl

theorem aux4913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4913 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4913 (by decide)]
  rfl

theorem aux4914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4914 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4914 (by decide)]
  rfl

theorem aux4915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4915 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4915 (by decide)]
  rfl

theorem aux4916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4916 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4916 (by decide)]
  rfl

theorem aux4917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4917 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4917 (by decide)]
  rfl

theorem aux4918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4918 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4918 (by decide)]
  rfl

theorem aux4919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4919 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4919 (by decide)]
  rfl

theorem aux4920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4920 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4920 (by decide)]
  rfl

theorem aux4921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4921 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4921 (by decide)]
  rfl

theorem aux4922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4922 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4922 (by decide)]
  rfl

theorem aux4923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4923 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4923 (by decide)]
  rfl

theorem aux4924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4924 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4924 (by decide)]
  rfl

theorem aux4925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4925 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4925 (by decide)]
  rfl

theorem aux4926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4926 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4926 (by decide)]
  rfl

theorem aux4927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4927 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4927 (by decide)]
  rfl

theorem aux4928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4928 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4928 (by decide)]
  rfl

theorem aux4929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4929 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4929 (by decide)]
  rfl

theorem aux4930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4930 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4930 (by decide)]
  rfl

theorem aux4931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4931 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4931 (by decide)]
  rfl

theorem aux4932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4932 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4932 (by decide)]
  rfl

theorem aux4933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4933 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4933 (by decide)]
  rfl

theorem aux4934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4934 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4934 (by decide)]
  rfl

theorem aux4935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4935 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4935 (by decide)]
  rfl

theorem aux4936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4936 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4936 (by decide)]
  rfl

theorem aux4937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4937 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4937 (by decide)]
  rfl

theorem aux4938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4938 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4938 (by decide)]
  rfl

theorem aux4939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4939 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4939 (by decide)]
  rfl

theorem aux4940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4940 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4940 (by decide)]
  rfl

theorem aux4941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4941 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4941 (by decide)]
  rfl

theorem aux4942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4942 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4942 (by decide)]
  rfl

theorem aux4943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4943 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4943 (by decide)]
  rfl

theorem aux4944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4944 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4944 (by decide)]
  rfl

theorem aux4945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4945 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4945 (by decide)]
  rfl

theorem aux4946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4946 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4946 (by decide)]
  rfl

theorem aux4947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4947 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4947 (by decide)]
  rfl

theorem aux4948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4948 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4948 (by decide)]
  rfl

theorem aux4949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4949 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4949 (by decide)]
  rfl

theorem aux4950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4950 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4950 (by decide)]
  rfl

theorem aux4951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4951 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4951 (by decide)]
  rfl

theorem aux4952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4952 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4952 (by decide)]
  rfl

theorem aux4953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4953 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4953 (by decide)]
  rfl

theorem aux4954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4954 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4954 (by decide)]
  rfl

theorem aux4955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4955 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4955 (by decide)]
  rfl

theorem aux4956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4956 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4956 (by decide)]
  rfl

theorem aux4957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4957 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4957 (by decide)]
  rfl

theorem aux4958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4958 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4958 (by decide)]
  rfl

theorem aux4959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4959 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4959 (by decide)]
  rfl

theorem aux4960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4960 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4960 (by decide)]
  rfl

theorem aux4961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4961 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4961 (by decide)]
  rfl

theorem aux4962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4962 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4962 (by decide)]
  rfl

theorem aux4963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4963 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4963 (by decide)]
  rfl

theorem aux4964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4964 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4964 (by decide)]
  rfl

theorem aux4965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4965 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4965 (by decide)]
  rfl

theorem aux4966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4966 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4966 (by decide)]
  rfl

theorem aux4967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4967 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4967 (by decide)]
  rfl

theorem aux4968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4968 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4968 (by decide)]
  rfl

theorem aux4969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4969 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4969 (by decide)]
  rfl

theorem aux4970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4970 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4970 (by decide)]
  rfl

theorem aux4971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4971 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4971 (by decide)]
  rfl

theorem aux4972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4972 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4972 (by decide)]
  rfl

theorem aux4973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4973 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4973 (by decide)]
  rfl

theorem aux4974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4974 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4974 (by decide)]
  rfl

theorem aux4975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4975 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4975 (by decide)]
  rfl

theorem aux4976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4976 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4976 (by decide)]
  rfl

theorem aux4977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4977 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4977 (by decide)]
  rfl

theorem aux4978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4978 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4978 (by decide)]
  rfl

theorem aux4979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4979 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4979 (by decide)]
  rfl

theorem aux4980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4980 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4980 (by decide)]
  rfl

theorem aux4981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4981 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4981 (by decide)]
  rfl

theorem aux4982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4982 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4982 (by decide)]
  rfl

theorem aux4983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4983 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4983 (by decide)]
  rfl

theorem aux4984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 4984 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_6 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 4984 (by decide)]
  rfl

theorem aux5037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5037 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5037 (by decide)]
  rfl

theorem aux5038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5038 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5038 (by decide)]
  rfl

theorem aux5039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5039 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5039 (by decide)]
  rfl

theorem aux5040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5040 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5040 (by decide)]
  rfl

theorem aux5041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5041 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5041 (by decide)]
  rfl

theorem aux5042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5042 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5042 (by decide)]
  rfl

theorem aux5043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5043 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5043 (by decide)]
  rfl

theorem aux5044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5044 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5044 (by decide)]
  rfl

theorem aux5045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5045 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5045 (by decide)]
  rfl

theorem aux5046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5046 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5046 (by decide)]
  rfl

theorem aux5047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5047 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5047 (by decide)]
  rfl

theorem aux5048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5048 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5048 (by decide)]
  rfl

theorem aux5049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5049 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5049 (by decide)]
  rfl

theorem aux5050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5050 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5050 (by decide)]
  rfl

theorem aux5051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5051 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5051 (by decide)]
  rfl

theorem aux5052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5052 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5052 (by decide)]
  rfl

theorem aux5053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5053 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5053 (by decide)]
  rfl

theorem aux5054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5054 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5054 (by decide)]
  rfl

theorem aux5055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5055 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5055 (by decide)]
  rfl

theorem aux5056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5056 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5056 (by decide)]
  rfl

theorem aux5057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5057 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5057 (by decide)]
  rfl

theorem aux5058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5058 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5058 (by decide)]
  rfl

theorem aux5059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5059 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5059 (by decide)]
  rfl

theorem aux5060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5060 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5060 (by decide)]
  rfl

theorem aux5061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5061 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5061 (by decide)]
  rfl

theorem aux5062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5062 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5062 (by decide)]
  rfl

theorem aux5063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5063 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5063 (by decide)]
  rfl

theorem aux5064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5064 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5064 (by decide)]
  rfl

theorem aux5065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5065 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5065 (by decide)]
  rfl

theorem aux5066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5066 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5066 (by decide)]
  rfl

theorem aux5067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5067 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5067 (by decide)]
  rfl

theorem aux5068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5068 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5068 (by decide)]
  rfl

theorem aux5069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5069 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5069 (by decide)]
  rfl

theorem aux5070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5070 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5070 (by decide)]
  rfl

theorem aux5071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5071 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5071 (by decide)]
  rfl

theorem aux5072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5072 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5072 (by decide)]
  rfl

theorem aux5073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5073 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5073 (by decide)]
  rfl

theorem aux5074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5074 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5074 (by decide)]
  rfl

theorem aux5075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5075 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5075 (by decide)]
  rfl

theorem aux5076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5076 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5076 (by decide)]
  rfl

theorem aux5077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5077 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5077 (by decide)]
  rfl

theorem aux5078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5078 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5078 (by decide)]
  rfl

theorem aux5079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5079 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5079 (by decide)]
  rfl

theorem aux5080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5080 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5080 (by decide)]
  rfl

theorem aux5081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5081 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5081 (by decide)]
  rfl

theorem aux5082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5082 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5082 (by decide)]
  rfl

theorem aux5083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5083 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5083 (by decide)]
  rfl

theorem aux5084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5084 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5084 (by decide)]
  rfl

theorem aux5085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5085 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5085 (by decide)]
  rfl

theorem aux5086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5086 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5086 (by decide)]
  rfl

theorem aux5087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5087 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5087 (by decide)]
  rfl

theorem aux5088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5088 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5088 (by decide)]
  rfl

theorem aux5089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5089 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5089 (by decide)]
  rfl

theorem aux5090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5090 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5090 (by decide)]
  rfl

theorem aux5091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5091 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5091 (by decide)]
  rfl

theorem aux5092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5092 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5092 (by decide)]
  rfl

theorem aux5093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5093 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5093 (by decide)]
  rfl

theorem aux5094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5094 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5094 (by decide)]
  rfl

theorem aux5095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5095 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5095 (by decide)]
  rfl

theorem aux5096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5096 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5096 (by decide)]
  rfl

theorem aux5097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5097 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5097 (by decide)]
  rfl

theorem aux5098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5098 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5098 (by decide)]
  rfl

theorem aux5099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5099 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5099 (by decide)]
  rfl

theorem aux5100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5100 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5100 (by decide)]
  rfl

theorem aux5101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5101 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5101 (by decide)]
  rfl

theorem aux5102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5102 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5102 (by decide)]
  rfl

theorem aux5103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5103 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5103 (by decide)]
  rfl

theorem aux5104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5104 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5104 (by decide)]
  rfl

theorem aux5105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5105 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5105 (by decide)]
  rfl

theorem aux5106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5106 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5106 (by decide)]
  rfl

theorem aux5107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5107 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5107 (by decide)]
  rfl

theorem aux5108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5108 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5108 (by decide)]
  rfl

theorem aux5109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5109 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5109 (by decide)]
  rfl

theorem aux5110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5110 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5110 (by decide)]
  rfl

theorem aux5111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5111 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5111 (by decide)]
  rfl

theorem aux5112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5112 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5112 (by decide)]
  rfl

theorem aux5113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5113 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5113 (by decide)]
  rfl

theorem aux5114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5114 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5114 (by decide)]
  rfl

theorem aux5115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5115 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5115 (by decide)]
  rfl

theorem aux5116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5116 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5116 (by decide)]
  rfl

theorem aux5117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5117 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5117 (by decide)]
  rfl

theorem aux5118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5118 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5118 (by decide)]
  rfl

theorem aux5119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5119 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5119 (by decide)]
  rfl

theorem aux5120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5120 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5120 (by decide)]
  rfl

theorem aux5121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5121 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5121 (by decide)]
  rfl

theorem aux5122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5122 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5122 (by decide)]
  rfl

theorem aux5123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5123 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5123 (by decide)]
  rfl

theorem aux5124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5124 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5124 (by decide)]
  rfl

theorem aux5125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5125 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5125 (by decide)]
  rfl

theorem aux5126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5126 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5126 (by decide)]
  rfl

theorem aux5127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5127 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5127 (by decide)]
  rfl

theorem aux5128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5128 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5128 (by decide)]
  rfl

theorem aux5129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5129 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5129 (by decide)]
  rfl

theorem aux5130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5130 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5130 (by decide)]
  rfl

theorem aux5131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5131 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5131 (by decide)]
  rfl

theorem aux5132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5132 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5132 (by decide)]
  rfl

theorem aux5133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5133 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5133 (by decide)]
  rfl

theorem aux5134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5134 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_7 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5134 (by decide)]
  rfl

theorem aux5177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5177 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5177 (by decide)]
  rfl

theorem aux5178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5178 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5178 (by decide)]
  rfl

theorem aux5179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5179 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5179 (by decide)]
  rfl

theorem aux5180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5180 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5180 (by decide)]
  rfl

theorem aux5181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5181 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5181 (by decide)]
  rfl

theorem aux5182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5182 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5182 (by decide)]
  rfl

theorem aux5183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5183 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5183 (by decide)]
  rfl

theorem aux5184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5184 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5184 (by decide)]
  rfl

theorem aux5185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5185 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5185 (by decide)]
  rfl

theorem aux5186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5186 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5186 (by decide)]
  rfl

theorem aux5187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5187 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5187 (by decide)]
  rfl

theorem aux5188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5188 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5188 (by decide)]
  rfl

theorem aux5189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5189 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5189 (by decide)]
  rfl

theorem aux5190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5190 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5190 (by decide)]
  rfl

theorem aux5191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5191 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532486) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5191 (by decide)]
  rfl

theorem aux5192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5192 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532486) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532486) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5192 (by decide)]
  rfl

theorem aux5193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5193 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5193 (by decide)]
  rfl

theorem aux5194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5194 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5194 (by decide)]
  rfl

theorem aux5195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5195 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5195 (by decide)]
  rfl

theorem aux5196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5196 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5196 (by decide)]
  rfl

theorem aux5197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5197 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5197 (by decide)]
  rfl

theorem aux5198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5198 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5198 (by decide)]
  rfl

theorem aux5199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5199 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532485) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5199 (by decide)]
  rfl

theorem aux5200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5200 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532485) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532485) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5200 (by decide)]
  rfl

theorem aux5201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5201 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5201 (by decide)]
  rfl

theorem aux5202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5202 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5202 (by decide)]
  rfl

theorem aux5203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5203 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5203 (by decide)]
  rfl

theorem aux5204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5204 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5204 (by decide)]
  rfl

theorem aux5205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5205 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5205 (by decide)]
  rfl

theorem aux5206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5206 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5206 (by decide)]
  rfl

theorem aux5207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5207 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532484) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5207 (by decide)]
  rfl

theorem aux5208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5208 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532484) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532484) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5208 (by decide)]
  rfl

theorem aux5209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5209 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5209 (by decide)]
  rfl

theorem aux5210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5210 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5210 (by decide)]
  rfl

theorem aux5211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5211 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5211 (by decide)]
  rfl

theorem aux5212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5212 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5212 (by decide)]
  rfl

theorem aux5213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5213 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5213 (by decide)]
  rfl

theorem aux5214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5214 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5214 (by decide)]
  rfl

theorem aux5215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5215 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532483) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5215 (by decide)]
  rfl

theorem aux5216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5216 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532483) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532483) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5216 (by decide)]
  rfl

theorem aux5217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5217 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5217 (by decide)]
  rfl

theorem aux5218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5218 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5218 (by decide)]
  rfl

theorem aux5219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5219 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5219 (by decide)]
  rfl

theorem aux5220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5220 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5220 (by decide)]
  rfl

theorem aux5221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5221 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5221 (by decide)]
  rfl

theorem aux5222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5222 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5222 (by decide)]
  rfl

theorem aux5223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5223 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532482) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5223 (by decide)]
  rfl

theorem aux5224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5224 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532482) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532482) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5224 (by decide)]
  rfl

theorem aux5225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5225 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5225 (by decide)]
  rfl

theorem aux5226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5226 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5226 (by decide)]
  rfl

theorem aux5227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5227 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5227 (by decide)]
  rfl

theorem aux5228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5228 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5228 (by decide)]
  rfl

theorem aux5229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5229 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5229 (by decide)]
  rfl

theorem aux5230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5230 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5230 (by decide)]
  rfl

theorem aux5231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5231 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532481) ∧ Paired.Projects G t B (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5231 (by decide)]
  rfl

theorem aux5232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5232 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 2]) pair_1 (PairedIndex.edgeSet 532481) ∧ Paired.Projects G t A (PairedIndex.edgeSet 532481) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5232 (by decide)]
  rfl

theorem aux5320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5320 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5320 (by decide)]
  rfl

theorem aux5322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5322 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5322 (by decide)]
  rfl

theorem aux5324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5324 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5324 (by decide)]
  rfl

theorem aux5326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5326 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5326 (by decide)]
  rfl

theorem aux5328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5328 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5328 (by decide)]
  rfl

theorem aux5330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5330 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5330 (by decide)]
  rfl

theorem aux5332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5332 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5332 (by decide)]
  rfl

theorem aux5334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5334 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5334 (by decide)]
  rfl

theorem aux5336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5336 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5336 (by decide)]
  rfl

theorem aux5338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5338 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5338 (by decide)]
  rfl

theorem aux5340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5340 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5340 (by decide)]
  rfl

theorem aux5342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5342 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5342 (by decide)]
  rfl

theorem aux5344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5344 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5344 (by decide)]
  rfl

theorem aux5346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5346 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5346 (by decide)]
  rfl

theorem aux5348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5348 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5348 (by decide)]
  rfl

theorem aux5350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5350 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5350 (by decide)]
  rfl

theorem aux5352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5352 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5352 (by decide)]
  rfl

theorem aux5354 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5354 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5354 (by decide)]
  rfl

theorem aux5356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5356 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5356 (by decide)]
  rfl

theorem aux5358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5358 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5358 (by decide)]
  rfl

theorem aux5360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5360 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5360 (by decide)]
  rfl

theorem aux5362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5362 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5362 (by decide)]
  rfl

theorem aux5364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5364 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5364 (by decide)]
  rfl

theorem aux5366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5366 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5366 (by decide)]
  rfl

theorem aux5368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5368 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5368 (by decide)]
  rfl

theorem aux5370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5370 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5370 (by decide)]
  rfl

theorem aux5372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5372 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5372 (by decide)]
  rfl

theorem aux5374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5374 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5374 (by decide)]
  rfl

theorem aux5376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5376 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5376 (by decide)]
  rfl

theorem aux5378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5378 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5378 (by decide)]
  rfl

theorem aux5380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5380 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5380 (by decide)]
  rfl

theorem aux5382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5382 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5382 (by decide)]
  rfl

theorem aux5384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5384 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5384 (by decide)]
  rfl

theorem aux5386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5386 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5386 (by decide)]
  rfl

theorem aux5388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5388 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5388 (by decide)]
  rfl

theorem aux5390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5390 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5390 (by decide)]
  rfl

theorem aux5392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5392 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5392 (by decide)]
  rfl

theorem aux5394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5394 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5394 (by decide)]
  rfl

theorem aux5396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5396 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5396 (by decide)]
  rfl

theorem aux5398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5398 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5398 (by decide)]
  rfl

theorem aux5400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5400 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5400 (by decide)]
  rfl

theorem aux5402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5402 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5402 (by decide)]
  rfl

theorem aux5404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5404 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5404 (by decide)]
  rfl

theorem aux5406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5406 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5406 (by decide)]
  rfl

theorem aux5408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5408 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5408 (by decide)]
  rfl

theorem aux5410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5410 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5410 (by decide)]
  rfl

theorem aux5412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5412 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5412 (by decide)]
  rfl

theorem aux5414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5414 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5414 (by decide)]
  rfl

theorem aux5416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5416 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5416 (by decide)]
  rfl

theorem aux5418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5418 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5418 (by decide)]
  rfl

theorem aux5420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5420 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5420 (by decide)]
  rfl

theorem aux5422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5422 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5422 (by decide)]
  rfl

theorem aux5424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5424 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5424 (by decide)]
  rfl

theorem aux5426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5426 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5426 (by decide)]
  rfl

theorem aux5428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5428 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5428 (by decide)]
  rfl

theorem aux5430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5430 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5430 (by decide)]
  rfl

theorem aux5432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5432 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5432 (by decide)]
  rfl

theorem aux5434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5434 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5434 (by decide)]
  rfl

theorem aux5436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5436 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5436 (by decide)]
  rfl

theorem aux5438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5438 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5438 (by decide)]
  rfl

theorem aux5440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5440 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5440 (by decide)]
  rfl

theorem aux5442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5442 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5442 (by decide)]
  rfl

theorem aux5444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5444 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5444 (by decide)]
  rfl

theorem aux5446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5446 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5446 (by decide)]
  rfl

theorem aux5448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5448 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5448 (by decide)]
  rfl

theorem aux5450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5450 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5450 (by decide)]
  rfl

theorem aux5452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5452 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5452 (by decide)]
  rfl

theorem aux5454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5454 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5454 (by decide)]
  rfl

theorem aux5456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5456 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5456 (by decide)]
  rfl

theorem aux5458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5458 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5458 (by decide)]
  rfl

theorem aux5460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5460 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5460 (by decide)]
  rfl

theorem aux5462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5462 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5462 (by decide)]
  rfl

theorem aux5464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5464 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5464 (by decide)]
  rfl

theorem aux5466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5466 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5466 (by decide)]
  rfl

theorem aux5468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5468 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5468 (by decide)]
  rfl

theorem aux5470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5470 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5470 (by decide)]
  rfl

theorem aux5472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5472 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5472 (by decide)]
  rfl

theorem aux5474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5474 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5474 (by decide)]
  rfl

theorem aux5476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5476 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5476 (by decide)]
  rfl

theorem aux5478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5478 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5478 (by decide)]
  rfl

theorem aux5480 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5480 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5480 (by decide)]
  rfl

theorem aux5482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5482 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5482 (by decide)]
  rfl

theorem aux5484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5484 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5484 (by decide)]
  rfl

theorem aux5486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5486 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5486 (by decide)]
  rfl

theorem aux5488 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5488 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5488 (by decide)]
  rfl

theorem aux5490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5490 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5490 (by decide)]
  rfl

theorem aux5492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5492 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5492 (by decide)]
  rfl

theorem aux5494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5494 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5494 (by decide)]
  rfl

theorem aux5496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5496 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5496 (by decide)]
  rfl

theorem aux5498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5498 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5498 (by decide)]
  rfl

theorem aux5500 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5500 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5500 (by decide)]
  rfl

theorem aux5502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5502 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5502 (by decide)]
  rfl

theorem aux5504 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5504 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5504 (by decide)]
  rfl

theorem aux5506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5506 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5506 (by decide)]
  rfl

theorem aux5508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5508 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5508 (by decide)]
  rfl

theorem aux5510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5510 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5510 (by decide)]
  rfl

theorem aux5512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5512 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5512 (by decide)]
  rfl

theorem aux5514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5514 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_8 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5514 (by decide)]
  rfl

theorem aux5515 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5515 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5515 (by decide)]
  rfl

theorem aux5516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5516 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5516 (by decide)]
  rfl

theorem aux5517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5517 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5517 (by decide)]
  rfl

theorem aux5518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5518 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5518 (by decide)]
  rfl

theorem aux5519 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5519 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5519 (by decide)]
  rfl

theorem aux5520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5520 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5520 (by decide)]
  rfl

theorem aux5521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5521 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5521 (by decide)]
  rfl

theorem aux5522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5522 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5522 (by decide)]
  rfl

theorem aux5523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5523 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5523 (by decide)]
  rfl

theorem aux5524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5524 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5524 (by decide)]
  rfl

theorem aux5525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5525 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5525 (by decide)]
  rfl

theorem aux5526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5526 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5526 (by decide)]
  rfl

theorem aux5527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5527 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5527 (by decide)]
  rfl

theorem aux5528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5528 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5528 (by decide)]
  rfl

theorem aux5529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5529 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5529 (by decide)]
  rfl

theorem aux5530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5530 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5530 (by decide)]
  rfl

theorem aux5531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5531 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5531 (by decide)]
  rfl

theorem aux5532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5532 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310912) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310912) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5532 (by decide)]
  rfl

theorem aux5533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5533 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5533 (by decide)]
  rfl

theorem aux5534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5534 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5534 (by decide)]
  rfl

theorem aux5535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5535 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5535 (by decide)]
  rfl

theorem aux5536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5536 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5536 (by decide)]
  rfl

theorem aux5537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5537 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5537 (by decide)]
  rfl

theorem aux5538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5538 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270528) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270528) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5538 (by decide)]
  rfl

theorem aux5539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5539 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5539 (by decide)]
  rfl

theorem aux5540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5540 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5540 (by decide)]
  rfl

theorem aux5541 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5541 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5541 (by decide)]
  rfl

theorem aux5542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5542 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5542 (by decide)]
  rfl

theorem aux5543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5543 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t B (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5543 (by decide)]
  rfl

theorem aux5544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5544 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 130) ∧ Paired.Projects G t A (PairedIndex.edgeSet 130) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5544 (by decide)]
  rfl

theorem aux5545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5545 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5545 (by decide)]
  rfl

theorem aux5546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5546 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310850) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310850) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5546 (by decide)]
  rfl

theorem aux5547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5547 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5547 (by decide)]
  rfl

theorem aux5548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5548 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056898) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056898) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5548 (by decide)]
  rfl

theorem aux5549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5549 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5549 (by decide)]
  rfl

theorem aux5550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5550 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048706) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048706) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5550 (by decide)]
  rfl

theorem aux5551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5551 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5551 (by decide)]
  rfl

theorem aux5552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270466) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270466) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5552 (by decide)]
  rfl

theorem aux5553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5553 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5553 (by decide)]
  rfl

theorem aux5554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262274) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262274) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5554 (by decide)]
  rfl

theorem aux5555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5555 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5555 (by decide)]
  rfl

theorem aux5556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5556 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8322) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8322) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5556 (by decide)]
  rfl

theorem aux5557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5557 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5557 (by decide)]
  rfl

theorem aux5558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5558 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t A (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5558 (by decide)]
  rfl

theorem aux5559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5559 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5559 (by decide)]
  rfl

theorem aux5560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5560 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310849) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310849) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5560 (by decide)]
  rfl

theorem aux5561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5561 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5561 (by decide)]
  rfl

theorem aux5562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5562 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056897) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056897) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5562 (by decide)]
  rfl

theorem aux5563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5563 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5563 (by decide)]
  rfl

theorem aux5564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5564 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5564 (by decide)]
  rfl

theorem aux5565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5565 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5565 (by decide)]
  rfl

theorem aux5566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5566 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5566 (by decide)]
  rfl

theorem aux5567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5567 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5567 (by decide)]
  rfl

theorem aux5568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5568 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262273) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262273) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5568 (by decide)]
  rfl

theorem aux5569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5569 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5569 (by decide)]
  rfl

theorem aux5570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5570 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8321) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8321) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5570 (by decide)]
  rfl

theorem aux5571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5571 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5571 (by decide)]
  rfl

theorem aux5572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5572 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t A (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5572 (by decide)]
  rfl

theorem aux5573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5573 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5573 (by decide)]
  rfl

theorem aux5574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5574 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310848) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310848) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5574 (by decide)]
  rfl

theorem aux5575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5575 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5575 (by decide)]
  rfl

theorem aux5576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5576 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056896) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056896) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5576 (by decide)]
  rfl

theorem aux5577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5577 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5577 (by decide)]
  rfl

theorem aux5578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5578 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5578 (by decide)]
  rfl

theorem aux5579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5579 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5579 (by decide)]
  rfl

theorem aux5580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5580 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5580 (by decide)]
  rfl

theorem aux5581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5581 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5581 (by decide)]
  rfl

theorem aux5582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5582 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262272) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262272) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5582 (by decide)]
  rfl

theorem aux5583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5583 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5583 (by decide)]
  rfl

theorem aux5584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5584 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8320) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8320) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5584 (by decide)]
  rfl

theorem aux5585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5585 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t B (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5585 (by decide)]
  rfl

theorem aux5586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5586 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 68) ∧ Paired.Projects G t A (PairedIndex.edgeSet 68) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5586 (by decide)]
  rfl

theorem aux5587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5587 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5587 (by decide)]
  rfl

theorem aux5588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5588 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310788) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310788) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5588 (by decide)]
  rfl

theorem aux5589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5589 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5589 (by decide)]
  rfl

theorem aux5590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5590 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056836) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056836) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5590 (by decide)]
  rfl

theorem aux5591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5591 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5591 (by decide)]
  rfl

theorem aux5592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5592 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048644) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048644) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5592 (by decide)]
  rfl

theorem aux5593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5593 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5593 (by decide)]
  rfl

theorem aux5594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5594 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270404) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270404) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5594 (by decide)]
  rfl

theorem aux5595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5595 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5595 (by decide)]
  rfl

theorem aux5596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262212) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262212) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5596 (by decide)]
  rfl

theorem aux5597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5597 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5597 (by decide)]
  rfl

theorem aux5598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8260) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8260) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5598 (by decide)]
  rfl

theorem aux5599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5599 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5599 (by decide)]
  rfl

theorem aux5600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t A (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5600 (by decide)]
  rfl

theorem aux5601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5601 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5601 (by decide)]
  rfl

theorem aux5602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310785) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310785) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5602 (by decide)]
  rfl

theorem aux5603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5603 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5603 (by decide)]
  rfl

theorem aux5604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056833) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056833) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5604 (by decide)]
  rfl

theorem aux5605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5605 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5605 (by decide)]
  rfl

theorem aux5606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5606 (by decide)]
  rfl

theorem aux5607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5607 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5607 (by decide)]
  rfl

theorem aux5608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5608 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5608 (by decide)]
  rfl

theorem aux5609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5609 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5609 (by decide)]
  rfl

theorem aux5610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5610 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262209) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262209) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5610 (by decide)]
  rfl

theorem aux5611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5611 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5611 (by decide)]
  rfl

theorem aux5612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5612 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8257) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8257) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5612 (by decide)]
  rfl

theorem aux5613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5613 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5613 (by decide)]
  rfl

theorem aux5614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5614 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t A (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5614 (by decide)]
  rfl

theorem aux5615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5615 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5615 (by decide)]
  rfl

theorem aux5616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5616 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310784) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5616 (by decide)]
  rfl

theorem aux5617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5617 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5617 (by decide)]
  rfl

theorem aux5618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5618 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056832) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056832) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5618 (by decide)]
  rfl

theorem aux5619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5619 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5619 (by decide)]
  rfl

theorem aux5620 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5620 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5620 (by decide)]
  rfl

theorem aux5621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5621 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5621 (by decide)]
  rfl

theorem aux5622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5622 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5622 (by decide)]
  rfl

theorem aux5623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5623 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5623 (by decide)]
  rfl

theorem aux5624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5624 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262208) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5624 (by decide)]
  rfl

theorem aux5625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5625 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5625 (by decide)]
  rfl

theorem aux5626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5626 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8256) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8256) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5626 (by decide)]
  rfl

theorem aux5627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5627 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5627 (by decide)]
  rfl

theorem aux5628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5628 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5628 (by decide)]
  rfl

theorem aux5629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5629 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5629 (by decide)]
  rfl

theorem aux5630 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5630 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5630 (by decide)]
  rfl

theorem aux5631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5631 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5631 (by decide)]
  rfl

theorem aux5632 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5632 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5632 (by decide)]
  rfl

theorem aux5633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5633 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5633 (by decide)]
  rfl

theorem aux5634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5634 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5634 (by decide)]
  rfl

theorem aux5635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5635 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5635 (by decide)]
  rfl

theorem aux5636 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5636 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5636 (by decide)]
  rfl

theorem aux5637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5637 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5637 (by decide)]
  rfl

theorem aux5638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5638 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5638 (by decide)]
  rfl

theorem aux5639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5639 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5639 (by decide)]
  rfl

theorem aux5640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5640 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5640 (by decide)]
  rfl

theorem aux5641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5641 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5641 (by decide)]
  rfl

theorem aux5642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5642 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5642 (by decide)]
  rfl

theorem aux5643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5643 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5643 (by decide)]
  rfl

theorem aux5644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5644 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5644 (by decide)]
  rfl

theorem aux5645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5645 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5645 (by decide)]
  rfl

theorem aux5646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5646 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5646 (by decide)]
  rfl

theorem aux5647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5647 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5647 (by decide)]
  rfl

theorem aux5648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5648 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5648 (by decide)]
  rfl

theorem aux5649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5649 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5649 (by decide)]
  rfl

theorem aux5650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5650 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5650 (by decide)]
  rfl

theorem aux5651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5651 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5651 (by decide)]
  rfl

theorem aux5652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5652 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5652 (by decide)]
  rfl

theorem aux5653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5653 (by decide)]
  rfl

theorem aux5654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5654 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5654 (by decide)]
  rfl

theorem aux5655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5655 (by decide)]
  rfl

theorem aux5656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5656 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5656 (by decide)]
  rfl

theorem aux5657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5657 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5657 (by decide)]
  rfl

theorem aux5658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5658 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5658 (by decide)]
  rfl

theorem aux5659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5659 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5659 (by decide)]
  rfl

theorem aux5660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5660 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5660 (by decide)]
  rfl

theorem aux5661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5661 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5661 (by decide)]
  rfl

theorem aux5662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5662 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5662 (by decide)]
  rfl

theorem aux5663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5663 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5663 (by decide)]
  rfl

theorem aux5664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5664 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5664 (by decide)]
  rfl

theorem aux5665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5665 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5665 (by decide)]
  rfl

theorem aux5666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5666 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5666 (by decide)]
  rfl

theorem aux5667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5667 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5667 (by decide)]
  rfl

theorem aux5668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5668 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5668 (by decide)]
  rfl

theorem aux5669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5669 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5669 (by decide)]
  rfl

theorem aux5670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5670 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5670 (by decide)]
  rfl

theorem aux5671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5671 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5671 (by decide)]
  rfl

theorem aux5672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5672 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5672 (by decide)]
  rfl

theorem aux5673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5673 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5673 (by decide)]
  rfl

theorem aux5674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5674 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5674 (by decide)]
  rfl

theorem aux5675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5675 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5675 (by decide)]
  rfl

theorem aux5676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5676 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5676 (by decide)]
  rfl

theorem aux5677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5677 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5677 (by decide)]
  rfl

theorem aux5678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5678 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5678 (by decide)]
  rfl

theorem aux5679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5679 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5679 (by decide)]
  rfl

theorem aux5680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5680 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5680 (by decide)]
  rfl

theorem aux5681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5681 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5681 (by decide)]
  rfl

theorem aux5682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5682 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5682 (by decide)]
  rfl

theorem aux5683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5683 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5683 (by decide)]
  rfl

theorem aux5684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5684 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5684 (by decide)]
  rfl

theorem aux5685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5685 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5685 (by decide)]
  rfl

theorem aux5686 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5686 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5686 (by decide)]
  rfl

theorem aux5687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5687 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5687 (by decide)]
  rfl

theorem aux5688 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5688 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5688 (by decide)]
  rfl

theorem aux5689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5689 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5689 (by decide)]
  rfl

theorem aux5690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5690 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5690 (by decide)]
  rfl

theorem aux5691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5691 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5691 (by decide)]
  rfl

theorem aux5692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5692 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5692 (by decide)]
  rfl

theorem aux5693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5693 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5693 (by decide)]
  rfl

theorem aux5694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5694 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5694 (by decide)]
  rfl

theorem aux5695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5695 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5695 (by decide)]
  rfl

theorem aux5696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5696 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5696 (by decide)]
  rfl

theorem aux5697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5697 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5697 (by decide)]
  rfl

theorem aux5698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5698 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5698 (by decide)]
  rfl

theorem aux5699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5699 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5699 (by decide)]
  rfl

theorem aux5700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5700 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5700 (by decide)]
  rfl

theorem aux5701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5701 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5701 (by decide)]
  rfl

theorem aux5702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5702 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5702 (by decide)]
  rfl

theorem aux5703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5703 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5703 (by decide)]
  rfl

theorem aux5704 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5704 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5704 (by decide)]
  rfl

theorem aux5705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5705 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5705 (by decide)]
  rfl

theorem aux5706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5706 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5706 (by decide)]
  rfl

theorem aux5707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5707 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5707 (by decide)]
  rfl

theorem aux5708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5708 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5708 (by decide)]
  rfl

theorem aux5709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5709 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5709 (by decide)]
  rfl

theorem aux5710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5710 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_9 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5710 (by decide)]
  rfl

theorem aux5721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5721 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5721 (by decide)]
  rfl

theorem aux5722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5722 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5722 (by decide)]
  rfl

theorem aux5723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5723 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5723 (by decide)]
  rfl

theorem aux5724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5724 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5724 (by decide)]
  rfl

theorem aux5725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5725 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5725 (by decide)]
  rfl

theorem aux5726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5726 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5726 (by decide)]
  rfl

theorem aux5727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5727 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5727 (by decide)]
  rfl

theorem aux5728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5728 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5728 (by decide)]
  rfl

theorem aux5729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5729 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5729 (by decide)]
  rfl

theorem aux5730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5730 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5730 (by decide)]
  rfl

theorem aux5731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5731 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5731 (by decide)]
  rfl

theorem aux5732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5732 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5732 (by decide)]
  rfl

theorem aux5733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5733 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5733 (by decide)]
  rfl

theorem aux5734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5734 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5734 (by decide)]
  rfl

theorem aux5735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5735 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5735 (by decide)]
  rfl

theorem aux5736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5736 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5736 (by decide)]
  rfl

theorem aux5737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5737 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5737 (by decide)]
  rfl

theorem aux5738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5738 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5738 (by decide)]
  rfl

theorem aux5739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5739 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5739 (by decide)]
  rfl

theorem aux5740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5740 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5740 (by decide)]
  rfl

theorem aux5741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5741 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5741 (by decide)]
  rfl

theorem aux5742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5742 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5742 (by decide)]
  rfl

theorem aux5743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5743 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5743 (by decide)]
  rfl

theorem aux5744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5744 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5744 (by decide)]
  rfl

theorem aux5745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5745 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5745 (by decide)]
  rfl

theorem aux5746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5746 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5746 (by decide)]
  rfl

theorem aux5747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5747 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5747 (by decide)]
  rfl

theorem aux5748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5748 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5748 (by decide)]
  rfl

theorem aux5749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5749 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5749 (by decide)]
  rfl

theorem aux5750 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5750 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5750 (by decide)]
  rfl

theorem aux5751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5751 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5751 (by decide)]
  rfl

theorem aux5752 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5752 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5752 (by decide)]
  rfl

theorem aux5753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5753 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5753 (by decide)]
  rfl

theorem aux5754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5754 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5754 (by decide)]
  rfl

theorem aux5755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5755 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5755 (by decide)]
  rfl

theorem aux5756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5756 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5756 (by decide)]
  rfl

theorem aux5757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5757 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5757 (by decide)]
  rfl

theorem aux5758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5758 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5758 (by decide)]
  rfl

theorem aux5759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5759 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5759 (by decide)]
  rfl

theorem aux5760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5760 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5760 (by decide)]
  rfl

theorem aux5761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5761 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5761 (by decide)]
  rfl

theorem aux5762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5762 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5762 (by decide)]
  rfl

theorem aux5763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5763 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5763 (by decide)]
  rfl

theorem aux5764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5764 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5764 (by decide)]
  rfl

theorem aux5765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5765 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5765 (by decide)]
  rfl

theorem aux5766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5766 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5766 (by decide)]
  rfl

theorem aux5767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5767 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5767 (by decide)]
  rfl

theorem aux5768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5768 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5768 (by decide)]
  rfl

theorem aux5769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5769 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5769 (by decide)]
  rfl

theorem aux5770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5770 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5770 (by decide)]
  rfl

theorem aux5771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5771 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5771 (by decide)]
  rfl

theorem aux5772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5772 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5772 (by decide)]
  rfl

theorem aux5773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5773 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5773 (by decide)]
  rfl

theorem aux5774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5774 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5774 (by decide)]
  rfl

theorem aux5775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5775 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5775 (by decide)]
  rfl

theorem aux5776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5776 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5776 (by decide)]
  rfl

theorem aux5777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5777 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5777 (by decide)]
  rfl

theorem aux5778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5778 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5778 (by decide)]
  rfl

theorem aux5779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5779 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5779 (by decide)]
  rfl

theorem aux5780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5780 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5780 (by decide)]
  rfl

theorem aux5781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5781 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5781 (by decide)]
  rfl

theorem aux5782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5782 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5782 (by decide)]
  rfl

theorem aux5783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5783 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5783 (by decide)]
  rfl

theorem aux5784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5784 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5784 (by decide)]
  rfl

theorem aux5785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5785 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5785 (by decide)]
  rfl

theorem aux5786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5786 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5786 (by decide)]
  rfl

theorem aux5787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5787 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5787 (by decide)]
  rfl

theorem aux5788 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5788 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5788 (by decide)]
  rfl

theorem aux5789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5789 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5789 (by decide)]
  rfl

theorem aux5790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5790 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5790 (by decide)]
  rfl

theorem aux5791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5791 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5791 (by decide)]
  rfl

theorem aux5792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5792 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5792 (by decide)]
  rfl

theorem aux5793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5793 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5793 (by decide)]
  rfl

theorem aux5794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5794 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5794 (by decide)]
  rfl

theorem aux5795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5795 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5795 (by decide)]
  rfl

theorem aux5796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5796 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5796 (by decide)]
  rfl

theorem aux5797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5797 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5797 (by decide)]
  rfl

theorem aux5798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5798 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5798 (by decide)]
  rfl

theorem aux5799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5799 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5799 (by decide)]
  rfl

theorem aux5800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5800 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5800 (by decide)]
  rfl

theorem aux5801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5801 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5801 (by decide)]
  rfl

theorem aux5802 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5802 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5802 (by decide)]
  rfl

theorem aux5803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5803 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5803 (by decide)]
  rfl

theorem aux5804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5804 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5804 (by decide)]
  rfl

theorem aux5805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5805 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5805 (by decide)]
  rfl

theorem aux5806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5806 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5806 (by decide)]
  rfl

theorem aux5807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5807 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5807 (by decide)]
  rfl

theorem aux5808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5808 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5808 (by decide)]
  rfl

theorem aux5809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5809 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5809 (by decide)]
  rfl

theorem aux5810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5810 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5810 (by decide)]
  rfl

theorem aux5811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5811 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5811 (by decide)]
  rfl

theorem aux5812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5812 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5812 (by decide)]
  rfl

theorem aux5813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5813 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5813 (by decide)]
  rfl

theorem aux5814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5814 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5814 (by decide)]
  rfl

theorem aux5815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5815 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5815 (by decide)]
  rfl

theorem aux5816 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5816 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5816 (by decide)]
  rfl

theorem aux5817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5817 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5817 (by decide)]
  rfl

theorem aux5818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5818 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_2 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5818 (by decide)]
  rfl

theorem aux5819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5819 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5819 (by decide)]
  rfl

theorem aux5820 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5820 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5820 (by decide)]
  rfl

theorem aux5821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5821 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5821 (by decide)]
  rfl

theorem aux5822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5822 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310720) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310720) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5822 (by decide)]
  rfl

theorem aux5823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5823 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5823 (by decide)]
  rfl

theorem aux5824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5824 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056768) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5824 (by decide)]
  rfl

theorem aux5825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5825 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5825 (by decide)]
  rfl

theorem aux5826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5826 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5826 (by decide)]
  rfl

theorem aux5827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5827 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5827 (by decide)]
  rfl

theorem aux5828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5828 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270336) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270336) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5828 (by decide)]
  rfl

theorem aux5829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5829 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5829 (by decide)]
  rfl

theorem aux5830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5830 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262144) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262144) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5830 (by decide)]
  rfl

theorem aux5831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5831 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5831 (by decide)]
  rfl

theorem aux5832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5832 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5832 (by decide)]
  rfl

theorem aux5833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5833 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5833 (by decide)]
  rfl

theorem aux5834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5834 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5834 (by decide)]
  rfl

theorem aux5835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5835 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5835 (by decide)]
  rfl

theorem aux5836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5836 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310726) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310726) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5836 (by decide)]
  rfl

theorem aux5837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5837 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5837 (by decide)]
  rfl

theorem aux5838 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5838 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056774) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056774) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5838 (by decide)]
  rfl

theorem aux5839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5839 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5839 (by decide)]
  rfl

theorem aux5840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5840 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5840 (by decide)]
  rfl

theorem aux5841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5841 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5841 (by decide)]
  rfl

theorem aux5842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5842 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270342) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270342) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5842 (by decide)]
  rfl

theorem aux5843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5843 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5843 (by decide)]
  rfl

theorem aux5844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5844 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262150) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262150) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5844 (by decide)]
  rfl

theorem aux5845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5845 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5845 (by decide)]
  rfl

theorem aux5846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5846 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8198) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8198) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5846 (by decide)]
  rfl

theorem aux5847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5847 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5847 (by decide)]
  rfl

theorem aux5848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5848 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5848 (by decide)]
  rfl

theorem aux5849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5849 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5849 (by decide)]
  rfl

theorem aux5850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5850 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310725) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310725) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5850 (by decide)]
  rfl

theorem aux5851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5851 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5851 (by decide)]
  rfl

theorem aux5852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5852 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056773) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056773) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5852 (by decide)]
  rfl

theorem aux5853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5853 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5853 (by decide)]
  rfl

theorem aux5854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5854 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5854 (by decide)]
  rfl

theorem aux5855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5855 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5855 (by decide)]
  rfl

theorem aux5856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5856 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270341) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270341) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5856 (by decide)]
  rfl

theorem aux5857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5857 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5857 (by decide)]
  rfl

theorem aux5858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5858 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262149) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262149) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5858 (by decide)]
  rfl

theorem aux5859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5859 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5859 (by decide)]
  rfl

theorem aux5860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5860 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8197) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8197) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5860 (by decide)]
  rfl

theorem aux5861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5861 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5861 (by decide)]
  rfl

theorem aux5862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5862 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5862 (by decide)]
  rfl

theorem aux5863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5863 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5863 (by decide)]
  rfl

theorem aux5864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5864 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310724) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310724) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5864 (by decide)]
  rfl

theorem aux5865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5865 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5865 (by decide)]
  rfl

theorem aux5866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5866 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056772) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056772) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5866 (by decide)]
  rfl

theorem aux5867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5867 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5867 (by decide)]
  rfl

theorem aux5868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5868 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5868 (by decide)]
  rfl

theorem aux5869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5869 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5869 (by decide)]
  rfl

theorem aux5870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5870 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270340) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270340) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5870 (by decide)]
  rfl

theorem aux5871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5871 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5871 (by decide)]
  rfl

theorem aux5872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5872 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262148) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262148) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5872 (by decide)]
  rfl

theorem aux5873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5873 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5873 (by decide)]
  rfl

theorem aux5874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5874 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8196) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8196) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5874 (by decide)]
  rfl

theorem aux5875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5875 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5875 (by decide)]
  rfl

theorem aux5876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5876 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5876 (by decide)]
  rfl

theorem aux5877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5877 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5877 (by decide)]
  rfl

theorem aux5878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5878 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310723) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310723) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5878 (by decide)]
  rfl

theorem aux5879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5879 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5879 (by decide)]
  rfl

theorem aux5880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5880 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056771) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056771) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5880 (by decide)]
  rfl

theorem aux5881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5881 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5881 (by decide)]
  rfl

theorem aux5882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5882 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5882 (by decide)]
  rfl

theorem aux5883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5883 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5883 (by decide)]
  rfl

theorem aux5884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5884 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270339) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270339) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5884 (by decide)]
  rfl

theorem aux5885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5885 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5885 (by decide)]
  rfl

theorem aux5886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5886 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262147) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262147) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5886 (by decide)]
  rfl

theorem aux5887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5887 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5887 (by decide)]
  rfl

theorem aux5888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5888 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8195) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8195) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5888 (by decide)]
  rfl

theorem aux5889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5889 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5889 (by decide)]
  rfl

theorem aux5890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5890 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5890 (by decide)]
  rfl

theorem aux5891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5891 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5891 (by decide)]
  rfl

theorem aux5892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5892 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310722) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310722) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5892 (by decide)]
  rfl

theorem aux5893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5893 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5893 (by decide)]
  rfl

theorem aux5894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5894 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056770) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056770) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5894 (by decide)]
  rfl

theorem aux5895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5895 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5895 (by decide)]
  rfl

theorem aux5896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5896 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5896 (by decide)]
  rfl

theorem aux5897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5897 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5897 (by decide)]
  rfl

theorem aux5898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5898 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270338) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270338) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5898 (by decide)]
  rfl

theorem aux5899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5899 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5899 (by decide)]
  rfl

theorem aux5900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5900 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262146) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262146) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5900 (by decide)]
  rfl

theorem aux5901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5901 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5901 (by decide)]
  rfl

theorem aux5902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5902 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8194) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8194) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5902 (by decide)]
  rfl

theorem aux5903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5903 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5903 (by decide)]
  rfl

theorem aux5904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5904 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5904 (by decide)]
  rfl

theorem aux5905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5905 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5905 (by decide)]
  rfl

theorem aux5906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5906 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1310721) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1310721) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5906 (by decide)]
  rfl

theorem aux5907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5907 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5907 (by decide)]
  rfl

theorem aux5908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5908 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1056769) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1056769) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5908 (by decide)]
  rfl

theorem aux5909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5909 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5909 (by decide)]
  rfl

theorem aux5910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5910 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5910 (by decide)]
  rfl

theorem aux5911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5911 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t B (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5911 (by decide)]
  rfl

theorem aux5912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5912 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 270337) ∧ Paired.Projects G t A (PairedIndex.edgeSet 270337) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5912 (by decide)]
  rfl

theorem aux5913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5913 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t B (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5913 (by decide)]
  rfl

theorem aux5914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5914 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 262145) ∧ Paired.Projects G t A (PairedIndex.edgeSet 262145) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5914 (by decide)]
  rfl

theorem aux5915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5915 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5915 (by decide)]
  rfl

theorem aux5916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 5916 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 0, 1, 2, 3, 3]) pair_1 (PairedIndex.edgeSet 8193) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8193) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 5916 (by decide)]
  rfl

theorem aux6661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6661 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6661 (by decide)]
  rfl

theorem aux6663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6663 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6663 (by decide)]
  rfl

theorem aux6667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6667 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6667 (by decide)]
  rfl

theorem aux6669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6669 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6669 (by decide)]
  rfl

theorem aux6675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6675 ↔ Paired.Projects G t B (PairedIndex.edgeSet 528408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6675 (by decide)]
  rfl

theorem aux6677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6677 ↔ Paired.Projects G t A (PairedIndex.edgeSet 528408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6677 (by decide)]
  rfl

theorem aux6681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6681 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6681 (by decide)]
  rfl

theorem aux6683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6683 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6683 (by decide)]
  rfl

theorem aux6685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6685 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6685 (by decide)]
  rfl

theorem aux6687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6687 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6687 (by decide)]
  rfl

theorem aux6689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6689 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6689 (by decide)]
  rfl

theorem aux6691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6691 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6691 (by decide)]
  rfl

theorem aux6695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6695 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6695 (by decide)]
  rfl

theorem aux6697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6697 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6697 (by decide)]
  rfl

theorem aux6703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6703 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179665) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6703 (by decide)]
  rfl

theorem aux6705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6705 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179665) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6705 (by decide)]
  rfl

theorem aux6709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6709 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6709 (by decide)]
  rfl

theorem aux6711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6711 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6711 (by decide)]
  rfl

theorem aux6717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6717 ↔ Paired.Projects G t B (PairedIndex.edgeSet 528401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6717 (by decide)]
  rfl

theorem aux6719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6719 ↔ Paired.Projects G t A (PairedIndex.edgeSet 528401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6719 (by decide)]
  rfl

theorem aux6723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6723 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6723 (by decide)]
  rfl

theorem aux6725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6725 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6725 (by decide)]
  rfl

theorem aux6727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6727 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135185) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6727 (by decide)]
  rfl

theorem aux6729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6729 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135185) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6729 (by decide)]
  rfl

theorem aux6731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6731 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6731 (by decide)]
  rfl

theorem aux6733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6733 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6733 (by decide)]
  rfl

theorem aux6737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6737 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6737 (by decide)]
  rfl

theorem aux6739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6739 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6739 (by decide)]
  rfl

theorem aux6745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6745 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6745 (by decide)]
  rfl

theorem aux6747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6747 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6747 (by decide)]
  rfl

theorem aux6751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6751 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6751 (by decide)]
  rfl

theorem aux6753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6753 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6753 (by decide)]
  rfl

theorem aux6759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6759 ↔ Paired.Projects G t B (PairedIndex.edgeSet 528400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6759 (by decide)]
  rfl

theorem aux6761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6761 ↔ Paired.Projects G t A (PairedIndex.edgeSet 528400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6761 (by decide)]
  rfl

theorem aux6765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6765 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6765 (by decide)]
  rfl

theorem aux6767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6767 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6767 (by decide)]
  rfl

theorem aux6769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6769 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6769 (by decide)]
  rfl

theorem aux6771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6771 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6771 (by decide)]
  rfl

theorem aux6773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6773 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6773 (by decide)]
  rfl

theorem aux6775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6775 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6775 (by decide)]
  rfl

theorem aux6787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6787 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179657) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6787 (by decide)]
  rfl

theorem aux6789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6789 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179657) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6789 (by decide)]
  rfl

theorem aux6793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6793 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6793 (by decide)]
  rfl

theorem aux6795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6795 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6795 (by decide)]
  rfl

theorem aux6801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6801 ↔ Paired.Projects G t B (PairedIndex.edgeSet 528393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6801 (by decide)]
  rfl

theorem aux6803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6803 ↔ Paired.Projects G t A (PairedIndex.edgeSet 528393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6803 (by decide)]
  rfl

theorem aux6807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6807 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6807 (by decide)]
  rfl

theorem aux6809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6809 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6809 (by decide)]
  rfl

theorem aux6811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6811 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135177) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6811 (by decide)]
  rfl

theorem aux6813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6813 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135177) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6813 (by decide)]
  rfl

theorem aux6815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6815 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6815 (by decide)]
  rfl

theorem aux6817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6817 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6817 (by decide)]
  rfl

theorem aux6821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6821 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6821 (by decide)]
  rfl

theorem aux6823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6823 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6823 (by decide)]
  rfl

theorem aux6829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6829 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6829 (by decide)]
  rfl

theorem aux6831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6831 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6831 (by decide)]
  rfl

theorem aux6835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6835 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6835 (by decide)]
  rfl

theorem aux6837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6837 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6837 (by decide)]
  rfl

theorem aux6843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6843 ↔ Paired.Projects G t B (PairedIndex.edgeSet 528392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6843 (by decide)]
  rfl

theorem aux6845 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6845 ↔ Paired.Projects G t A (PairedIndex.edgeSet 528392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6845 (by decide)]
  rfl

theorem aux6849 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6849 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6849 (by decide)]
  rfl

theorem aux6851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6851 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6851 (by decide)]
  rfl

theorem aux6853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6853 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6853 (by decide)]
  rfl

theorem aux6855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6855 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6855 (by decide)]
  rfl

theorem aux6871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6871 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6871 (by decide)]
  rfl

theorem aux6873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6873 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6873 (by decide)]
  rfl

theorem aux6877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6877 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6877 (by decide)]
  rfl

theorem aux6879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6879 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6879 (by decide)]
  rfl

theorem aux6885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6885 ↔ Paired.Projects G t B (PairedIndex.edgeSet 528385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6885 (by decide)]
  rfl

theorem aux6887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6887 ↔ Paired.Projects G t A (PairedIndex.edgeSet 528385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6887 (by decide)]
  rfl

theorem aux6891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6891 ↔ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6891 (by decide)]
  rfl

theorem aux6893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6893 ↔ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6893 (by decide)]
  rfl

theorem aux6895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6895 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6895 (by decide)]
  rfl

theorem aux6897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6897 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6897 (by decide)]
  rfl

theorem aux6933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6933 ↔ Paired.Projects G t A (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6933 (by decide)]
  rfl

theorem aux6961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6961 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6961 (by decide)]
  rfl

theorem aux6963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6963 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6963 (by decide)]
  rfl

theorem aux6965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6965 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6965 (by decide)]
  rfl

theorem aux6967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6967 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6967 (by decide)]
  rfl

theorem aux6969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6969 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6969 (by decide)]
  rfl

theorem aux6971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6971 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6971 (by decide)]
  rfl

theorem aux6973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6973 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6973 (by decide)]
  rfl

theorem aux6975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6975 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6975 (by decide)]
  rfl

theorem aux6977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6977 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6977 (by decide)]
  rfl

theorem aux6979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6979 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6979 (by decide)]
  rfl

theorem aux6981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6981 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6981 (by decide)]
  rfl

theorem aux6983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6983 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6983 (by decide)]
  rfl

theorem aux6985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6985 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6985 (by decide)]
  rfl

theorem aux6987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 6987 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 6987 (by decide)]
  rfl

theorem aux7003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7003 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7003 (by decide)]
  rfl

theorem aux7005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7005 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7005 (by decide)]
  rfl

theorem aux7007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7007 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7007 (by decide)]
  rfl

theorem aux7009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7009 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7009 (by decide)]
  rfl

theorem aux7011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7011 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7011 (by decide)]
  rfl

theorem aux7013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7013 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7013 (by decide)]
  rfl

theorem aux7015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7015 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7015 (by decide)]
  rfl

theorem aux7017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7017 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7017 (by decide)]
  rfl

theorem aux7019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7019 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7019 (by decide)]
  rfl

theorem aux7021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7021 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7021 (by decide)]
  rfl

theorem aux7023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7023 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7023 (by decide)]
  rfl

theorem aux7025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7025 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7025 (by decide)]
  rfl

theorem aux7027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7027 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7027 (by decide)]
  rfl

theorem aux7029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7029 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7029 (by decide)]
  rfl

theorem aux7047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7047 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7047 (by decide)]
  rfl

theorem aux7049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7049 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7049 (by decide)]
  rfl

theorem aux7055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7055 ↔ Paired.Projects G t B (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7055 (by decide)]
  rfl

theorem aux7057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7057 ↔ Paired.Projects G t A (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7057 (by decide)]
  rfl

theorem aux7077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7077 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7077 (by decide)]
  rfl

theorem aux7079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7079 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7079 (by decide)]
  rfl

theorem aux7081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7081 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7081 (by decide)]
  rfl

theorem aux7083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7083 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7083 (by decide)]
  rfl

theorem aux7085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7085 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7085 (by decide)]
  rfl

theorem aux7087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7087 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7087 (by decide)]
  rfl

theorem aux7089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7089 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7089 (by decide)]
  rfl

theorem aux7091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7091 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7091 (by decide)]
  rfl

theorem aux7093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7093 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7093 (by decide)]
  rfl

theorem aux7095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7095 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7095 (by decide)]
  rfl

theorem aux7097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7097 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7097 (by decide)]
  rfl

theorem aux7099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7099 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7099 (by decide)]
  rfl

theorem aux7101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7101 ↔ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7101 (by decide)]
  rfl

theorem aux7103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7103 ↔ Paired.Projects G t A (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7103 (by decide)]
  rfl

theorem aux7119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7119 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7119 (by decide)]
  rfl

theorem aux7121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7121 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7121 (by decide)]
  rfl

theorem aux7123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7123 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7123 (by decide)]
  rfl

theorem aux7125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7125 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7125 (by decide)]
  rfl

theorem aux7127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7127 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7127 (by decide)]
  rfl

theorem aux7129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7129 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7129 (by decide)]
  rfl

theorem aux7135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7135 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7135 (by decide)]
  rfl

theorem aux7137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7137 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7137 (by decide)]
  rfl

theorem aux7139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7139 ↔ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7139 (by decide)]
  rfl

theorem aux7141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7141 ↔ Paired.Projects G t A (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7141 (by decide)]
  rfl

theorem aux7161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7161 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7161 (by decide)]
  rfl

theorem aux7163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7163 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7163 (by decide)]
  rfl

theorem aux7165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7165 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7165 (by decide)]
  rfl

theorem aux7167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7167 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7167 (by decide)]
  rfl

theorem aux7169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7169 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7169 (by decide)]
  rfl

theorem aux7171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7171 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7171 (by decide)]
  rfl

theorem aux7173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7173 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7173 (by decide)]
  rfl

theorem aux7177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7177 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7177 (by decide)]
  rfl

theorem aux7179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7179 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7179 (by decide)]
  rfl

theorem aux7181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7181 ↔ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7181 (by decide)]
  rfl

theorem aux7183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7183 ↔ Paired.Projects G t A (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7183 (by decide)]
  rfl

theorem aux7551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7551 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7551 (by decide)]
  rfl

theorem aux7552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7552 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7552 (by decide)]
  rfl

theorem aux7553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7553 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7553 (by decide)]
  rfl

theorem aux7554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7554 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7554 (by decide)]
  rfl

theorem aux7555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7555 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7555 (by decide)]
  rfl

theorem aux7556 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7556 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7556 (by decide)]
  rfl

theorem aux7557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7557 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7557 (by decide)]
  rfl

theorem aux7558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7558 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7558 (by decide)]
  rfl

theorem aux7559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7559 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7559 (by decide)]
  rfl

theorem aux7560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7560 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7560 (by decide)]
  rfl

theorem aux7561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7561 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7561 (by decide)]
  rfl

theorem aux7562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7562 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7562 (by decide)]
  rfl

theorem aux7563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7563 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7563 (by decide)]
  rfl

theorem aux7564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7564 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7564 (by decide)]
  rfl

theorem aux7565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7565 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7565 (by decide)]
  rfl

theorem aux7566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7566 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7566 (by decide)]
  rfl

theorem aux7567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7567 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7567 (by decide)]
  rfl

theorem aux7568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7568 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7568 (by decide)]
  rfl

theorem aux7569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7569 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7569 (by decide)]
  rfl

theorem aux7570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7570 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7570 (by decide)]
  rfl

theorem aux7571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7571 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7571 (by decide)]
  rfl

theorem aux7572 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7572 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7572 (by decide)]
  rfl

theorem aux7573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7573 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7573 (by decide)]
  rfl

theorem aux7574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7574 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7574 (by decide)]
  rfl

theorem aux7575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7575 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7575 (by decide)]
  rfl

theorem aux7576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7576 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7576 (by decide)]
  rfl

theorem aux7577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7577 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7577 (by decide)]
  rfl

theorem aux7578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7578 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7578 (by decide)]
  rfl

theorem aux7579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7579 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7579 (by decide)]
  rfl

theorem aux7580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7580 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7580 (by decide)]
  rfl

theorem aux7581 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7581 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7581 (by decide)]
  rfl

theorem aux7582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7582 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7582 (by decide)]
  rfl

theorem aux7583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7583 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7583 (by decide)]
  rfl

theorem aux7584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7584 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7584 (by decide)]
  rfl

theorem aux7585 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7585 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7585 (by decide)]
  rfl

theorem aux7586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7586 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7586 (by decide)]
  rfl

theorem aux7587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7587 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7587 (by decide)]
  rfl

theorem aux7588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7588 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7588 (by decide)]
  rfl

theorem aux7589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7589 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7589 (by decide)]
  rfl

theorem aux7590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7590 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7590 (by decide)]
  rfl

theorem aux7591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7591 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7591 (by decide)]
  rfl

theorem aux7592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7592 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7592 (by decide)]
  rfl

theorem aux7593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7593 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7593 (by decide)]
  rfl

theorem aux7594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7594 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7594 (by decide)]
  rfl

theorem aux7595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7595 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7595 (by decide)]
  rfl

theorem aux7596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7596 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7596 (by decide)]
  rfl

theorem aux7597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7597 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7597 (by decide)]
  rfl

theorem aux7598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7598 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7598 (by decide)]
  rfl

theorem aux7599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7599 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7599 (by decide)]
  rfl

theorem aux7600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7600 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7600 (by decide)]
  rfl

theorem aux7601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7601 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7601 (by decide)]
  rfl

theorem aux7602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7602 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7602 (by decide)]
  rfl

theorem aux7603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7603 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7603 (by decide)]
  rfl

theorem aux7604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7604 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7604 (by decide)]
  rfl

theorem aux7605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7605 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7605 (by decide)]
  rfl

theorem aux7606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7606 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 2]) pair_0 (PairedIndex.edgeSet 528385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7606 (by decide)]
  rfl

theorem aux7607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7607 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7607 (by decide)]
  rfl

theorem aux7609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7609 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7609 (by decide)]
  rfl

theorem aux7611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7611 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7611 (by decide)]
  rfl

theorem aux7613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7613 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7613 (by decide)]
  rfl

theorem aux7615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7615 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7615 (by decide)]
  rfl

theorem aux7617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7617 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7617 (by decide)]
  rfl

theorem aux7619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7619 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7619 (by decide)]
  rfl

theorem aux7621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7621 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7621 (by decide)]
  rfl

theorem aux7623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7623 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179840) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179840) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7623 (by decide)]
  rfl

theorem aux7625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7625 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7625 (by decide)]
  rfl

theorem aux7627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7627 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048768) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048768) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7627 (by decide)]
  rfl

theorem aux7629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7629 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135360) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135360) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7629 (by decide)]
  rfl

theorem aux7631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7631 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131264) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131264) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7631 (by decide)]
  rfl

theorem aux7633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7633 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7633 (by decide)]
  rfl

theorem aux7635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7635 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7635 (by decide)]
  rfl

theorem aux7637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7637 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179784) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179784) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7637 (by decide)]
  rfl

theorem aux7639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7639 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052808) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052808) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7639 (by decide)]
  rfl

theorem aux7641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7641 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7641 (by decide)]
  rfl

theorem aux7643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7643 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7643 (by decide)]
  rfl

theorem aux7645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7645 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131208) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131208) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7645 (by decide)]
  rfl

theorem aux7647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7647 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7647 (by decide)]
  rfl

theorem aux7649 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7649 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 129) ∧ Paired.Projects G t B (PairedIndex.edgeSet 129) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7649 (by decide)]
  rfl

theorem aux7651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7651 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179777) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179777) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7651 (by decide)]
  rfl

theorem aux7653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7653 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052801) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052801) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7653 (by decide)]
  rfl

theorem aux7655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7655 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048705) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048705) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7655 (by decide)]
  rfl

theorem aux7657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7657 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7657 (by decide)]
  rfl

theorem aux7659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7659 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131201) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131201) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7659 (by decide)]
  rfl

theorem aux7661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7661 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4225) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4225) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7661 (by decide)]
  rfl

theorem aux7663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7663 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 128) ∧ Paired.Projects G t B (PairedIndex.edgeSet 128) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7663 (by decide)]
  rfl

theorem aux7665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7665 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179776) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179776) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7665 (by decide)]
  rfl

theorem aux7667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7667 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052800) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052800) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7667 (by decide)]
  rfl

theorem aux7669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7669 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048704) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048704) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7669 (by decide)]
  rfl

theorem aux7671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7671 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7671 (by decide)]
  rfl

theorem aux7673 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7673 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131200) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131200) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7673 (by decide)]
  rfl

theorem aux7675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7675 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4224) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4224) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7675 (by decide)]
  rfl

theorem aux7677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7677 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 80) ∧ Paired.Projects G t B (PairedIndex.edgeSet 80) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7677 (by decide)]
  rfl

theorem aux7679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7679 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179728) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179728) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7679 (by decide)]
  rfl

theorem aux7681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7681 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052752) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052752) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7681 (by decide)]
  rfl

theorem aux7683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7683 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7683 (by decide)]
  rfl

theorem aux7685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7685 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135248) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135248) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7685 (by decide)]
  rfl

theorem aux7687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7687 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131152) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131152) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7687 (by decide)]
  rfl

theorem aux7689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7689 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7689 (by decide)]
  rfl

theorem aux7691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7691 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 65) ∧ Paired.Projects G t B (PairedIndex.edgeSet 65) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7691 (by decide)]
  rfl

theorem aux7693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7693 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179713) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179713) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7693 (by decide)]
  rfl

theorem aux7695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7695 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052737) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052737) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7695 (by decide)]
  rfl

theorem aux7697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7697 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048641) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048641) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7697 (by decide)]
  rfl

theorem aux7699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7699 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135233) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135233) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7699 (by decide)]
  rfl

theorem aux7701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7701 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131137) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131137) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7701 (by decide)]
  rfl

theorem aux7703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7703 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4161) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4161) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7703 (by decide)]
  rfl

theorem aux7705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7705 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 64) ∧ Paired.Projects G t B (PairedIndex.edgeSet 64) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7705 (by decide)]
  rfl

theorem aux7707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7707 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179712) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179712) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7707 (by decide)]
  rfl

theorem aux7709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7709 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052736) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052736) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7709 (by decide)]
  rfl

theorem aux7711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7711 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048640) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048640) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7711 (by decide)]
  rfl

theorem aux7713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7713 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135232) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135232) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7713 (by decide)]
  rfl

theorem aux7715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7715 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131136) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131136) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7715 (by decide)]
  rfl

theorem aux7717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7717 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4160) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4160) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7717 (by decide)]
  rfl

theorem aux7719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7719 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7719 (by decide)]
  rfl

theorem aux7721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7721 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7721 (by decide)]
  rfl

theorem aux7723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7723 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7723 (by decide)]
  rfl

theorem aux7725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7725 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7725 (by decide)]
  rfl

theorem aux7727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7727 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7727 (by decide)]
  rfl

theorem aux7729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7729 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7729 (by decide)]
  rfl

theorem aux7731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7731 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7731 (by decide)]
  rfl

theorem aux7733 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7733 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7733 (by decide)]
  rfl

theorem aux7735 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7735 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179665) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179665) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7735 (by decide)]
  rfl

theorem aux7737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7737 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7737 (by decide)]
  rfl

theorem aux7739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7739 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7739 (by decide)]
  rfl

theorem aux7741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7741 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135185) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135185) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7741 (by decide)]
  rfl

theorem aux7743 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7743 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7743 (by decide)]
  rfl

theorem aux7745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7745 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7745 (by decide)]
  rfl

theorem aux7747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7747 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7747 (by decide)]
  rfl

theorem aux7749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7749 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7749 (by decide)]
  rfl

theorem aux7751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7751 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7751 (by decide)]
  rfl

theorem aux7753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7753 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7753 (by decide)]
  rfl

theorem aux7755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7755 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7755 (by decide)]
  rfl

theorem aux7757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7757 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7757 (by decide)]
  rfl

theorem aux7759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7759 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7759 (by decide)]
  rfl

theorem aux7761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7761 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7761 (by decide)]
  rfl

theorem aux7763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7763 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179657) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179657) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7763 (by decide)]
  rfl

theorem aux7765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7765 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7765 (by decide)]
  rfl

theorem aux7767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7767 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7767 (by decide)]
  rfl

theorem aux7769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7769 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135177) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7769 (by decide)]
  rfl

theorem aux7771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7771 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7771 (by decide)]
  rfl

theorem aux7773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7773 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7773 (by decide)]
  rfl

theorem aux7775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7775 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7775 (by decide)]
  rfl

theorem aux7777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7777 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7777 (by decide)]
  rfl

theorem aux7779 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7779 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7779 (by decide)]
  rfl

theorem aux7781 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7781 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7781 (by decide)]
  rfl

theorem aux7783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7783 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7783 (by decide)]
  rfl

theorem aux7785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7785 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7785 (by decide)]
  rfl

theorem aux7787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7787 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7787 (by decide)]
  rfl

theorem aux7789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7789 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7789 (by decide)]
  rfl

theorem aux7791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7791 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7791 (by decide)]
  rfl

theorem aux7793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7793 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7793 (by decide)]
  rfl

theorem aux7795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7795 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7795 (by decide)]
  rfl

theorem aux7797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7797 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7797 (by decide)]
  rfl

theorem aux7799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7799 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7799 (by decide)]
  rfl

theorem aux7801 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7801 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_9 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7801 (by decide)]
  rfl

theorem aux7855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7855 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7855 (by decide)]
  rfl

theorem aux7856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7856 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7856 (by decide)]
  rfl

theorem aux7857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7857 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7857 (by decide)]
  rfl

theorem aux7858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7858 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179648) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179648) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7858 (by decide)]
  rfl

theorem aux7859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7859 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7859 (by decide)]
  rfl

theorem aux7860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7860 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7860 (by decide)]
  rfl

theorem aux7861 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7861 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7861 (by decide)]
  rfl

theorem aux7862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7862 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7862 (by decide)]
  rfl

theorem aux7863 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7863 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7863 (by decide)]
  rfl

theorem aux7864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7864 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135168) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135168) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7864 (by decide)]
  rfl

theorem aux7865 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7865 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7865 (by decide)]
  rfl

theorem aux7866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7866 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7866 (by decide)]
  rfl

theorem aux7867 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7867 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7867 (by decide)]
  rfl

theorem aux7868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7868 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7868 (by decide)]
  rfl

theorem aux7869 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7869 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7869 (by decide)]
  rfl

theorem aux7870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7870 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7870 (by decide)]
  rfl

theorem aux7871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7871 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7871 (by decide)]
  rfl

theorem aux7872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7872 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7872 (by decide)]
  rfl

theorem aux7873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7873 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7873 (by decide)]
  rfl

theorem aux7874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7874 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7874 (by decide)]
  rfl

theorem aux7875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7875 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7875 (by decide)]
  rfl

theorem aux7876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7876 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7876 (by decide)]
  rfl

theorem aux7877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7877 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135192) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7877 (by decide)]
  rfl

theorem aux7878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7878 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135192) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135192) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7878 (by decide)]
  rfl

theorem aux7879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7879 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7879 (by decide)]
  rfl

theorem aux7880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7880 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7880 (by decide)]
  rfl

theorem aux7881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7881 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7881 (by decide)]
  rfl

theorem aux7882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7882 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7882 (by decide)]
  rfl

theorem aux7883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7883 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7883 (by decide)]
  rfl

theorem aux7884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7884 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7884 (by decide)]
  rfl

theorem aux7885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7885 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179665) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179665) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7885 (by decide)]
  rfl

theorem aux7886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7886 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179665) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179665) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7886 (by decide)]
  rfl

theorem aux7887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7887 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7887 (by decide)]
  rfl

theorem aux7888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7888 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7888 (by decide)]
  rfl

theorem aux7889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7889 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7889 (by decide)]
  rfl

theorem aux7890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7890 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7890 (by decide)]
  rfl

theorem aux7891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7891 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135185) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135185) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7891 (by decide)]
  rfl

theorem aux7892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7892 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135185) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135185) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7892 (by decide)]
  rfl

theorem aux7893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7893 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7893 (by decide)]
  rfl

theorem aux7894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7894 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7894 (by decide)]
  rfl

theorem aux7895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7895 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7895 (by decide)]
  rfl

theorem aux7896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7896 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7896 (by decide)]
  rfl

theorem aux7897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7897 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7897 (by decide)]
  rfl

theorem aux7898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7898 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7898 (by decide)]
  rfl

theorem aux7899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7899 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7899 (by decide)]
  rfl

theorem aux7900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7900 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179664) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179664) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7900 (by decide)]
  rfl

theorem aux7901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7901 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7901 (by decide)]
  rfl

theorem aux7902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7902 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7902 (by decide)]
  rfl

theorem aux7903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7903 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7903 (by decide)]
  rfl

theorem aux7904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7904 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7904 (by decide)]
  rfl

theorem aux7905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7905 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7905 (by decide)]
  rfl

theorem aux7906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7906 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135184) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135184) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7906 (by decide)]
  rfl

theorem aux7907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7907 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7907 (by decide)]
  rfl

theorem aux7908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7908 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7908 (by decide)]
  rfl

theorem aux7909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7909 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7909 (by decide)]
  rfl

theorem aux7910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7910 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7910 (by decide)]
  rfl

theorem aux7911 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7911 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7911 (by decide)]
  rfl

theorem aux7912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7912 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7912 (by decide)]
  rfl

theorem aux7913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7913 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179657) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179657) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7913 (by decide)]
  rfl

theorem aux7914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7914 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179657) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179657) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7914 (by decide)]
  rfl

theorem aux7915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7915 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7915 (by decide)]
  rfl

theorem aux7916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7916 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7916 (by decide)]
  rfl

theorem aux7917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7917 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7917 (by decide)]
  rfl

theorem aux7918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7918 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7918 (by decide)]
  rfl

theorem aux7919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7919 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135177) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135177) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7919 (by decide)]
  rfl

theorem aux7920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7920 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135177) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135177) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7920 (by decide)]
  rfl

theorem aux7921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7921 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7921 (by decide)]
  rfl

theorem aux7922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7922 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7922 (by decide)]
  rfl

theorem aux7923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7923 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7923 (by decide)]
  rfl

theorem aux7924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7924 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7924 (by decide)]
  rfl

theorem aux7925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7925 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7925 (by decide)]
  rfl

theorem aux7926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7926 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7926 (by decide)]
  rfl

theorem aux7927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7927 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7927 (by decide)]
  rfl

theorem aux7928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7928 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179656) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179656) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7928 (by decide)]
  rfl

theorem aux7929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7929 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7929 (by decide)]
  rfl

theorem aux7930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7930 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7930 (by decide)]
  rfl

theorem aux7931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7931 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7931 (by decide)]
  rfl

theorem aux7932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7932 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7932 (by decide)]
  rfl

theorem aux7933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7933 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7933 (by decide)]
  rfl

theorem aux7934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7934 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135176) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135176) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7934 (by decide)]
  rfl

theorem aux7935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7935 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7935 (by decide)]
  rfl

theorem aux7936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7936 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7936 (by decide)]
  rfl

theorem aux7937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7937 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7937 (by decide)]
  rfl

theorem aux7938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7938 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7938 (by decide)]
  rfl

theorem aux7939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7939 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7939 (by decide)]
  rfl

theorem aux7940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7940 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7940 (by decide)]
  rfl

theorem aux7941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7941 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7941 (by decide)]
  rfl

theorem aux7942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7942 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1179649) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1179649) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7942 (by decide)]
  rfl

theorem aux7943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7943 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7943 (by decide)]
  rfl

theorem aux7944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7944 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1052673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1052673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7944 (by decide)]
  rfl

theorem aux7945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7945 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7945 (by decide)]
  rfl

theorem aux7946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7946 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7946 (by decide)]
  rfl

theorem aux7947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7947 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t B (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7947 (by decide)]
  rfl

theorem aux7948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7948 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 135169) ∧ Paired.Projects G t A (PairedIndex.edgeSet 135169) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7948 (by decide)]
  rfl

theorem aux7949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7949 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7949 (by decide)]
  rfl

theorem aux7950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7950 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7950 (by decide)]
  rfl

theorem aux7951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7951 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7951 (by decide)]
  rfl

theorem aux7952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7952 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_1 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7952 (by decide)]
  rfl

theorem aux7953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7953 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7953 (by decide)]
  rfl

theorem aux7954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7954 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7954 (by decide)]
  rfl

theorem aux7955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7955 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7955 (by decide)]
  rfl

theorem aux7956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7956 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7956 (by decide)]
  rfl

theorem aux7957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7957 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7957 (by decide)]
  rfl

theorem aux7958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7958 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7958 (by decide)]
  rfl

theorem aux7959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7959 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7959 (by decide)]
  rfl

theorem aux7960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7960 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7960 (by decide)]
  rfl

theorem aux7961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7961 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7961 (by decide)]
  rfl

theorem aux7962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7962 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7962 (by decide)]
  rfl

theorem aux7963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7963 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7963 (by decide)]
  rfl

theorem aux7964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7964 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7964 (by decide)]
  rfl

theorem aux7965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7965 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7965 (by decide)]
  rfl

theorem aux7966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7966 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4120) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4120) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7966 (by decide)]
  rfl

theorem aux7967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7967 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7967 (by decide)]
  rfl

theorem aux7968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7968 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7968 (by decide)]
  rfl

theorem aux7969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7969 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7969 (by decide)]
  rfl

theorem aux7970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7970 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7970 (by decide)]
  rfl

theorem aux7971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7971 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7971 (by decide)]
  rfl

theorem aux7972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7972 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7972 (by decide)]
  rfl

theorem aux7973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7973 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7973 (by decide)]
  rfl

theorem aux7974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7974 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4113) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4113) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7974 (by decide)]
  rfl

theorem aux7975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7975 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7975 (by decide)]
  rfl

theorem aux7976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7976 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7976 (by decide)]
  rfl

theorem aux7977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7977 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7977 (by decide)]
  rfl

theorem aux7978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7978 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7978 (by decide)]
  rfl

theorem aux7979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7979 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7979 (by decide)]
  rfl

theorem aux7980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7980 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7980 (by decide)]
  rfl

theorem aux7981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7981 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7981 (by decide)]
  rfl

theorem aux7982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7982 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4112) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4112) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7982 (by decide)]
  rfl

theorem aux7983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7983 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7983 (by decide)]
  rfl

theorem aux7984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7984 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7984 (by decide)]
  rfl

theorem aux7985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7985 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7985 (by decide)]
  rfl

theorem aux7986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7986 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7986 (by decide)]
  rfl

theorem aux7987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7987 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7987 (by decide)]
  rfl

theorem aux7988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7988 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7988 (by decide)]
  rfl

theorem aux7989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7989 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7989 (by decide)]
  rfl

theorem aux7990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7990 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4105) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4105) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7990 (by decide)]
  rfl

theorem aux7991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7991 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7991 (by decide)]
  rfl

theorem aux7992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7992 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7992 (by decide)]
  rfl

theorem aux7993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7993 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7993 (by decide)]
  rfl

theorem aux7994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7994 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7994 (by decide)]
  rfl

theorem aux7995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7995 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7995 (by decide)]
  rfl

theorem aux7996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7996 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7996 (by decide)]
  rfl

theorem aux7997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7997 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7997 (by decide)]
  rfl

theorem aux7998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7998 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4104) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4104) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7998 (by decide)]
  rfl

theorem aux7999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 7999 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 7999 (by decide)]
  rfl

theorem aux8000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8000 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8000 (by decide)]
  rfl

theorem aux8001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8001 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8001 (by decide)]
  rfl

theorem aux8002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8002 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8002 (by decide)]
  rfl

theorem aux8003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8003 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8003 (by decide)]
  rfl

theorem aux8004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8004 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8004 (by decide)]
  rfl

theorem aux8005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8005 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8005 (by decide)]
  rfl

theorem aux8006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8006 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 4097) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4097) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8006 (by decide)]
  rfl

theorem aux8007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8007 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 528385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8007 (by decide)]
  rfl

theorem aux8008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8008 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 1, 3]) pair_2 (PairedIndex.edgeSet 528385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 528385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8008 (by decide)]
  rfl

theorem aux8389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8389 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8389 (by decide)]
  rfl

theorem aux8390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8390 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8390 (by decide)]
  rfl

theorem aux8391 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8391 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8391 (by decide)]
  rfl

theorem aux8392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8392 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8392 (by decide)]
  rfl

theorem aux8393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8393 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8393 (by decide)]
  rfl

theorem aux8394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8394 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8394 (by decide)]
  rfl

theorem aux8395 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8395 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8395 (by decide)]
  rfl

theorem aux8396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8396 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147456) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147456) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8396 (by decide)]
  rfl

theorem aux8397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8397 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8397 (by decide)]
  rfl

theorem aux8398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8398 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8398 (by decide)]
  rfl

theorem aux8399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8399 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8399 (by decide)]
  rfl

theorem aux8400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8400 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131096) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131096) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8400 (by decide)]
  rfl

theorem aux8401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8401 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8401 (by decide)]
  rfl

theorem aux8402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8402 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8402 (by decide)]
  rfl

theorem aux8403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8403 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8403 (by decide)]
  rfl

theorem aux8404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8404 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147480) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147480) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8404 (by decide)]
  rfl

theorem aux8405 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8405 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8405 (by decide)]
  rfl

theorem aux8406 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8406 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8406 (by decide)]
  rfl

theorem aux8407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8407 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8407 (by decide)]
  rfl

theorem aux8408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8408 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131089) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131089) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8408 (by decide)]
  rfl

theorem aux8409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8409 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8409 (by decide)]
  rfl

theorem aux8410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8410 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8410 (by decide)]
  rfl

theorem aux8411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8411 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147473) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8411 (by decide)]
  rfl

theorem aux8412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8412 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147473) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147473) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8412 (by decide)]
  rfl

theorem aux8413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8413 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8413 (by decide)]
  rfl

theorem aux8414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8414 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8414 (by decide)]
  rfl

theorem aux8415 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8415 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8415 (by decide)]
  rfl

theorem aux8416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8416 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131088) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131088) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8416 (by decide)]
  rfl

theorem aux8417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8417 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8417 (by decide)]
  rfl

theorem aux8418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8418 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8418 (by decide)]
  rfl

theorem aux8419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8419 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147472) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8419 (by decide)]
  rfl

theorem aux8420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8420 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147472) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147472) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8420 (by decide)]
  rfl

theorem aux8421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8421 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8421 (by decide)]
  rfl

theorem aux8422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8422 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8422 (by decide)]
  rfl

theorem aux8423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8423 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8423 (by decide)]
  rfl

theorem aux8424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8424 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131081) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131081) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8424 (by decide)]
  rfl

theorem aux8425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8425 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8425 (by decide)]
  rfl

theorem aux8426 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8426 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8426 (by decide)]
  rfl

theorem aux8427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8427 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8427 (by decide)]
  rfl

theorem aux8428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8428 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147465) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147465) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8428 (by decide)]
  rfl

theorem aux8429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8429 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8429 (by decide)]
  rfl

theorem aux8430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8430 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8430 (by decide)]
  rfl

theorem aux8431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8431 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8431 (by decide)]
  rfl

theorem aux8432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8432 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131080) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131080) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8432 (by decide)]
  rfl

theorem aux8433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8433 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8433 (by decide)]
  rfl

theorem aux8434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8434 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8434 (by decide)]
  rfl

theorem aux8435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8435 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8435 (by decide)]
  rfl

theorem aux8436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8436 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147464) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147464) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8436 (by decide)]
  rfl

theorem aux8437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8437 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8437 (by decide)]
  rfl

theorem aux8438 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8438 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8438 (by decide)]
  rfl

theorem aux8439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8439 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8439 (by decide)]
  rfl

theorem aux8440 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8440 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 131073) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131073) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8440 (by decide)]
  rfl

theorem aux8441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8441 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8441 (by decide)]
  rfl

theorem aux8442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8442 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8442 (by decide)]
  rfl

theorem aux8443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8443 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t B (PairedIndex.edgeSet 147457) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8443 (by decide)]
  rfl

theorem aux8444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8444 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 1]) pair_3 (PairedIndex.edgeSet 147457) ∧ Paired.Projects G t A (PairedIndex.edgeSet 147457) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8444 (by decide)]
  rfl

theorem aux8953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8953 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8953 (by decide)]
  rfl

theorem aux8954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8954 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8954 (by decide)]
  rfl

theorem aux8955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8955 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8955 (by decide)]
  rfl

theorem aux8956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8956 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8956 (by decide)]
  rfl

theorem aux8957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8957 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8957 (by decide)]
  rfl

theorem aux8958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8958 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8958 (by decide)]
  rfl

theorem aux8959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8959 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8959 (by decide)]
  rfl

theorem aux8960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8960 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8960 (by decide)]
  rfl

theorem aux8961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8961 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8961 (by decide)]
  rfl

theorem aux8962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8962 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8962 (by decide)]
  rfl

theorem aux8963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8963 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8963 (by decide)]
  rfl

theorem aux8964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8964 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8964 (by decide)]
  rfl

theorem aux8965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8965 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8965 (by decide)]
  rfl

theorem aux8966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8966 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8966 (by decide)]
  rfl

theorem aux8967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8967 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8967 (by decide)]
  rfl

theorem aux8968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8968 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8968 (by decide)]
  rfl

theorem aux8969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8969 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8969 (by decide)]
  rfl

theorem aux8970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8970 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8970 (by decide)]
  rfl

theorem aux8971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8971 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8971 (by decide)]
  rfl

theorem aux8972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8972 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8972 (by decide)]
  rfl

theorem aux8973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8973 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8973 (by decide)]
  rfl

theorem aux8974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8974 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8974 (by decide)]
  rfl

theorem aux8975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8975 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8975 (by decide)]
  rfl

theorem aux8976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8976 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8976 (by decide)]
  rfl

theorem aux8977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8977 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8977 (by decide)]
  rfl

theorem aux8978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8978 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8978 (by decide)]
  rfl

theorem aux8979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8979 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8979 (by decide)]
  rfl

theorem aux8980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8980 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8980 (by decide)]
  rfl

theorem aux8981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8981 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t B (PairedIndex.edgeSet 18) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8981 (by decide)]
  rfl

theorem aux8982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8982 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 18) ∧ Paired.Projects G t A (PairedIndex.edgeSet 18) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8982 (by decide)]
  rfl

theorem aux8983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8983 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8983 (by decide)]
  rfl

theorem aux8984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8984 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572882) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572882) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8984 (by decide)]
  rfl

theorem aux8985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8985 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8985 (by decide)]
  rfl

theorem aux8986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8986 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064978) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064978) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8986 (by decide)]
  rfl

theorem aux8987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8987 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8987 (by decide)]
  rfl

theorem aux8988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8988 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048594) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048594) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8988 (by decide)]
  rfl

theorem aux8989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8989 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8989 (by decide)]
  rfl

theorem aux8990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8990 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540690) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540690) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8990 (by decide)]
  rfl

theorem aux8991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8991 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8991 (by decide)]
  rfl

theorem aux8992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8992 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524306) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524306) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8992 (by decide)]
  rfl

theorem aux8993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8993 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8993 (by decide)]
  rfl

theorem aux8994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8994 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16402) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16402) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8994 (by decide)]
  rfl

theorem aux8995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8995 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8995 (by decide)]
  rfl

theorem aux8996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8996 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8996 (by decide)]
  rfl

theorem aux8997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8997 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8997 (by decide)]
  rfl

theorem aux8998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8998 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8998 (by decide)]
  rfl

theorem aux8999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 8999 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 8999 (by decide)]
  rfl

theorem aux9000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9000 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9000 (by decide)]
  rfl

theorem aux9001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9001 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9001 (by decide)]
  rfl

theorem aux9002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9002 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9002 (by decide)]
  rfl

theorem aux9003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9003 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9003 (by decide)]
  rfl

theorem aux9004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9004 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9004 (by decide)]
  rfl

theorem aux9005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9005 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9005 (by decide)]
  rfl

theorem aux9006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9006 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9006 (by decide)]
  rfl

theorem aux9007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9007 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9007 (by decide)]
  rfl

theorem aux9008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9008 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9008 (by decide)]
  rfl

theorem aux9009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9009 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9009 (by decide)]
  rfl

theorem aux9010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9010 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9010 (by decide)]
  rfl

theorem aux9011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9011 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9011 (by decide)]
  rfl

theorem aux9012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9012 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9012 (by decide)]
  rfl

theorem aux9013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9013 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9013 (by decide)]
  rfl

theorem aux9014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9014 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9014 (by decide)]
  rfl

theorem aux9015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9015 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9015 (by decide)]
  rfl

theorem aux9016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9016 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9016 (by decide)]
  rfl

theorem aux9017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9017 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9017 (by decide)]
  rfl

theorem aux9018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9018 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9018 (by decide)]
  rfl

theorem aux9019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9019 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9019 (by decide)]
  rfl

theorem aux9020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9020 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9020 (by decide)]
  rfl

theorem aux9021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9021 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9021 (by decide)]
  rfl

theorem aux9022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9022 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9022 (by decide)]
  rfl

theorem aux9023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9023 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t B (PairedIndex.edgeSet 12) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9023 (by decide)]
  rfl

theorem aux9024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9024 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 12) ∧ Paired.Projects G t A (PairedIndex.edgeSet 12) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9024 (by decide)]
  rfl

theorem aux9025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9025 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9025 (by decide)]
  rfl

theorem aux9026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9026 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572876) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572876) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9026 (by decide)]
  rfl

theorem aux9027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9027 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9027 (by decide)]
  rfl

theorem aux9028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9028 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064972) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064972) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9028 (by decide)]
  rfl

theorem aux9029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9029 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9029 (by decide)]
  rfl

theorem aux9030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9030 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048588) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048588) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9030 (by decide)]
  rfl

theorem aux9031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9031 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9031 (by decide)]
  rfl

theorem aux9032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9032 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540684) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540684) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9032 (by decide)]
  rfl

theorem aux9033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9033 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9033 (by decide)]
  rfl

theorem aux9034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9034 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524300) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524300) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9034 (by decide)]
  rfl

theorem aux9035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9035 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9035 (by decide)]
  rfl

theorem aux9036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9036 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16396) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16396) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9036 (by decide)]
  rfl

theorem aux9037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9037 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9037 (by decide)]
  rfl

theorem aux9038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9038 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9038 (by decide)]
  rfl

theorem aux9039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9039 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9039 (by decide)]
  rfl

theorem aux9040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9040 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9040 (by decide)]
  rfl

theorem aux9041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9041 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9041 (by decide)]
  rfl

theorem aux9042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9042 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9042 (by decide)]
  rfl

theorem aux9043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9043 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9043 (by decide)]
  rfl

theorem aux9044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9044 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9044 (by decide)]
  rfl

theorem aux9045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9045 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9045 (by decide)]
  rfl

theorem aux9046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9046 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9046 (by decide)]
  rfl

theorem aux9047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9047 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9047 (by decide)]
  rfl

theorem aux9048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9048 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9048 (by decide)]
  rfl

theorem aux9049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9049 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9049 (by decide)]
  rfl

theorem aux9050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9050 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9050 (by decide)]
  rfl

theorem aux9051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9051 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9051 (by decide)]
  rfl

theorem aux9052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9052 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9052 (by decide)]
  rfl

theorem aux9053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9053 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9053 (by decide)]
  rfl

theorem aux9054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9054 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9054 (by decide)]
  rfl

theorem aux9055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9055 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9055 (by decide)]
  rfl

theorem aux9056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9056 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9056 (by decide)]
  rfl

theorem aux9057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9057 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9057 (by decide)]
  rfl

theorem aux9058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9058 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9058 (by decide)]
  rfl

theorem aux9059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9059 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9059 (by decide)]
  rfl

theorem aux9060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9060 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9060 (by decide)]
  rfl

theorem aux9061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9061 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9061 (by decide)]
  rfl

theorem aux9062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9062 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9062 (by decide)]
  rfl

theorem aux9063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9063 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9063 (by decide)]
  rfl

theorem aux9064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9064 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9064 (by decide)]
  rfl

theorem aux9065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9065 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t B (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9065 (by decide)]
  rfl

theorem aux9066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9066 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 6) ∧ Paired.Projects G t A (PairedIndex.edgeSet 6) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9066 (by decide)]
  rfl

theorem aux9067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9067 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9067 (by decide)]
  rfl

theorem aux9068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9068 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572870) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572870) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9068 (by decide)]
  rfl

theorem aux9069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9069 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9069 (by decide)]
  rfl

theorem aux9070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9070 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064966) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064966) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9070 (by decide)]
  rfl

theorem aux9071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9071 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9071 (by decide)]
  rfl

theorem aux9072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9072 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048582) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048582) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9072 (by decide)]
  rfl

theorem aux9073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9073 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9073 (by decide)]
  rfl

theorem aux9074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9074 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540678) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540678) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9074 (by decide)]
  rfl

theorem aux9075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9075 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9075 (by decide)]
  rfl

theorem aux9076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9076 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524294) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524294) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9076 (by decide)]
  rfl

theorem aux9077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9077 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9077 (by decide)]
  rfl

theorem aux9078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9078 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16390) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16390) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9078 (by decide)]
  rfl

theorem aux9079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9079 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t B (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9079 (by decide)]
  rfl

theorem aux9080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9080 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 5) ∧ Paired.Projects G t A (PairedIndex.edgeSet 5) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9080 (by decide)]
  rfl

theorem aux9081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9081 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9081 (by decide)]
  rfl

theorem aux9082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9082 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572869) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572869) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9082 (by decide)]
  rfl

theorem aux9083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9083 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9083 (by decide)]
  rfl

theorem aux9084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9084 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064965) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064965) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9084 (by decide)]
  rfl

theorem aux9085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9085 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9085 (by decide)]
  rfl

theorem aux9086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9086 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048581) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048581) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9086 (by decide)]
  rfl

theorem aux9087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9087 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9087 (by decide)]
  rfl

theorem aux9088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9088 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540677) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540677) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9088 (by decide)]
  rfl

theorem aux9089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9089 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9089 (by decide)]
  rfl

theorem aux9090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9090 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524293) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524293) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9090 (by decide)]
  rfl

theorem aux9091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9091 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9091 (by decide)]
  rfl

theorem aux9092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9092 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16389) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16389) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9092 (by decide)]
  rfl

theorem aux9093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9093 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t B (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9093 (by decide)]
  rfl

theorem aux9094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9094 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 4) ∧ Paired.Projects G t A (PairedIndex.edgeSet 4) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9094 (by decide)]
  rfl

theorem aux9095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9095 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9095 (by decide)]
  rfl

theorem aux9096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9096 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572868) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572868) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9096 (by decide)]
  rfl

theorem aux9097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9097 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9097 (by decide)]
  rfl

theorem aux9098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9098 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064964) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064964) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9098 (by decide)]
  rfl

theorem aux9099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9099 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9099 (by decide)]
  rfl

theorem aux9100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9100 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048580) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048580) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9100 (by decide)]
  rfl

theorem aux9101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9101 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9101 (by decide)]
  rfl

theorem aux9102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9102 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540676) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540676) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9102 (by decide)]
  rfl

theorem aux9103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9103 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9103 (by decide)]
  rfl

theorem aux9104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9104 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524292) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524292) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9104 (by decide)]
  rfl

theorem aux9105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9105 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9105 (by decide)]
  rfl

theorem aux9106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9106 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16388) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16388) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9106 (by decide)]
  rfl

theorem aux9107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9107 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t B (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9107 (by decide)]
  rfl

theorem aux9108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9108 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 3) ∧ Paired.Projects G t A (PairedIndex.edgeSet 3) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9108 (by decide)]
  rfl

theorem aux9109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9109 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9109 (by decide)]
  rfl

theorem aux9110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9110 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572867) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572867) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9110 (by decide)]
  rfl

theorem aux9111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9111 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9111 (by decide)]
  rfl

theorem aux9112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9112 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064963) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064963) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9112 (by decide)]
  rfl

theorem aux9113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9113 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9113 (by decide)]
  rfl

theorem aux9114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9114 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048579) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048579) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9114 (by decide)]
  rfl

theorem aux9115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9115 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9115 (by decide)]
  rfl

theorem aux9116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9116 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540675) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540675) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9116 (by decide)]
  rfl

theorem aux9117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9117 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9117 (by decide)]
  rfl

theorem aux9118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9118 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524291) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524291) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9118 (by decide)]
  rfl

theorem aux9119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9119 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9119 (by decide)]
  rfl

theorem aux9120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9120 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16387) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16387) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9120 (by decide)]
  rfl

theorem aux9121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9121 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t B (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9121 (by decide)]
  rfl

theorem aux9122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9122 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 2) ∧ Paired.Projects G t A (PairedIndex.edgeSet 2) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9122 (by decide)]
  rfl

theorem aux9123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9123 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9123 (by decide)]
  rfl

theorem aux9124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9124 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572866) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572866) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9124 (by decide)]
  rfl

theorem aux9125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9125 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9125 (by decide)]
  rfl

theorem aux9126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9126 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064962) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064962) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9126 (by decide)]
  rfl

theorem aux9127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9127 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9127 (by decide)]
  rfl

theorem aux9128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9128 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048578) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048578) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9128 (by decide)]
  rfl

theorem aux9129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9129 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9129 (by decide)]
  rfl

theorem aux9130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9130 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540674) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540674) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9130 (by decide)]
  rfl

theorem aux9131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9131 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9131 (by decide)]
  rfl

theorem aux9132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9132 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524290) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524290) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9132 (by decide)]
  rfl

theorem aux9133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9133 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9133 (by decide)]
  rfl

theorem aux9134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9134 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16386) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16386) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9134 (by decide)]
  rfl

theorem aux9135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9135 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9135 (by decide)]
  rfl

theorem aux9136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9136 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9136 (by decide)]
  rfl

theorem aux9137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9137 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9137 (by decide)]
  rfl

theorem aux9138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9138 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9138 (by decide)]
  rfl

theorem aux9139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9139 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9139 (by decide)]
  rfl

theorem aux9140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9140 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9140 (by decide)]
  rfl

theorem aux9141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9141 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9141 (by decide)]
  rfl

theorem aux9142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9142 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9142 (by decide)]
  rfl

theorem aux9143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9143 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9143 (by decide)]
  rfl

theorem aux9144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9144 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9144 (by decide)]
  rfl

theorem aux9145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9145 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9145 (by decide)]
  rfl

theorem aux9146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9146 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9146 (by decide)]
  rfl

theorem aux9147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9147 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9147 (by decide)]
  rfl

theorem aux9148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9148 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_10 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9148 (by decide)]
  rfl

theorem aux9201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9201 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9201 (by decide)]
  rfl

theorem aux9202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9202 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9202 (by decide)]
  rfl

theorem aux9203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9203 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9203 (by decide)]
  rfl

theorem aux9204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9204 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572864) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572864) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9204 (by decide)]
  rfl

theorem aux9205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9205 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9205 (by decide)]
  rfl

theorem aux9206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9206 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064960) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064960) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9206 (by decide)]
  rfl

theorem aux9207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9207 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9207 (by decide)]
  rfl

theorem aux9208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9208 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048576) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048576) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9208 (by decide)]
  rfl

theorem aux9209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9209 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9209 (by decide)]
  rfl

theorem aux9210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9210 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540672) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540672) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9210 (by decide)]
  rfl

theorem aux9211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9211 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9211 (by decide)]
  rfl

theorem aux9212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9212 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524288) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524288) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9212 (by decide)]
  rfl

theorem aux9213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9213 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9213 (by decide)]
  rfl

theorem aux9214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9214 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9214 (by decide)]
  rfl

theorem aux9215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9215 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t B (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9215 (by decide)]
  rfl

theorem aux9216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9216 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 24) ∧ Paired.Projects G t A (PairedIndex.edgeSet 24) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9216 (by decide)]
  rfl

theorem aux9217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9217 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9217 (by decide)]
  rfl

theorem aux9218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9218 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572888) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572888) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9218 (by decide)]
  rfl

theorem aux9219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9219 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9219 (by decide)]
  rfl

theorem aux9220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9220 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064984) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064984) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9220 (by decide)]
  rfl

theorem aux9221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9221 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9221 (by decide)]
  rfl

theorem aux9222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9222 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048600) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048600) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9222 (by decide)]
  rfl

theorem aux9223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9223 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9223 (by decide)]
  rfl

theorem aux9224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9224 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540696) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540696) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9224 (by decide)]
  rfl

theorem aux9225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9225 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9225 (by decide)]
  rfl

theorem aux9226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9226 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524312) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524312) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9226 (by decide)]
  rfl

theorem aux9227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9227 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9227 (by decide)]
  rfl

theorem aux9228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9228 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16408) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16408) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9228 (by decide)]
  rfl

theorem aux9229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9229 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t B (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9229 (by decide)]
  rfl

theorem aux9230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9230 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 17) ∧ Paired.Projects G t A (PairedIndex.edgeSet 17) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9230 (by decide)]
  rfl

theorem aux9231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9231 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9231 (by decide)]
  rfl

theorem aux9232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9232 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572881) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572881) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9232 (by decide)]
  rfl

theorem aux9233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9233 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9233 (by decide)]
  rfl

theorem aux9234 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9234 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064977) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064977) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9234 (by decide)]
  rfl

theorem aux9235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9235 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9235 (by decide)]
  rfl

theorem aux9236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9236 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048593) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048593) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9236 (by decide)]
  rfl

theorem aux9237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9237 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9237 (by decide)]
  rfl

theorem aux9238 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9238 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540689) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540689) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9238 (by decide)]
  rfl

theorem aux9239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9239 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9239 (by decide)]
  rfl

theorem aux9240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9240 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524305) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524305) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9240 (by decide)]
  rfl

theorem aux9241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9241 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9241 (by decide)]
  rfl

theorem aux9242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9242 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16401) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16401) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9242 (by decide)]
  rfl

theorem aux9243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9243 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9243 (by decide)]
  rfl

theorem aux9244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9244 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9244 (by decide)]
  rfl

theorem aux9245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9245 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9245 (by decide)]
  rfl

theorem aux9246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9246 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572880) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572880) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9246 (by decide)]
  rfl

theorem aux9247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9247 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9247 (by decide)]
  rfl

theorem aux9248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9248 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064976) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064976) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9248 (by decide)]
  rfl

theorem aux9249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9249 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9249 (by decide)]
  rfl

theorem aux9250 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9250 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048592) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048592) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9250 (by decide)]
  rfl

theorem aux9251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9251 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9251 (by decide)]
  rfl

theorem aux9252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9252 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540688) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540688) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9252 (by decide)]
  rfl

theorem aux9253 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9253 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9253 (by decide)]
  rfl

theorem aux9254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9254 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524304) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524304) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9254 (by decide)]
  rfl

theorem aux9255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9255 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9255 (by decide)]
  rfl

theorem aux9256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9256 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16400) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16400) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9256 (by decide)]
  rfl

theorem aux9257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9257 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t B (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9257 (by decide)]
  rfl

theorem aux9258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9258 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 9) ∧ Paired.Projects G t A (PairedIndex.edgeSet 9) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9258 (by decide)]
  rfl

theorem aux9259 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9259 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9259 (by decide)]
  rfl

theorem aux9260 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9260 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572873) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572873) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9260 (by decide)]
  rfl

theorem aux9261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9261 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9261 (by decide)]
  rfl

theorem aux9262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9262 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064969) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064969) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9262 (by decide)]
  rfl

theorem aux9263 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9263 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9263 (by decide)]
  rfl

theorem aux9264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9264 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048585) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048585) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9264 (by decide)]
  rfl

theorem aux9265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9265 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9265 (by decide)]
  rfl

theorem aux9266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9266 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540681) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540681) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9266 (by decide)]
  rfl

theorem aux9267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9267 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9267 (by decide)]
  rfl

theorem aux9268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9268 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524297) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524297) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9268 (by decide)]
  rfl

theorem aux9269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9269 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9269 (by decide)]
  rfl

theorem aux9270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9270 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16393) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16393) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9270 (by decide)]
  rfl

theorem aux9271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9271 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t B (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9271 (by decide)]
  rfl

theorem aux9272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9272 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 8) ∧ Paired.Projects G t A (PairedIndex.edgeSet 8) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9272 (by decide)]
  rfl

theorem aux9273 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9273 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9273 (by decide)]
  rfl

theorem aux9274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9274 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572872) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572872) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9274 (by decide)]
  rfl

theorem aux9275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9275 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9275 (by decide)]
  rfl

theorem aux9276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9276 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064968) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064968) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9276 (by decide)]
  rfl

theorem aux9277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9277 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9277 (by decide)]
  rfl

theorem aux9278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9278 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048584) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048584) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9278 (by decide)]
  rfl

theorem aux9279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9279 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9279 (by decide)]
  rfl

theorem aux9280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9280 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540680) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540680) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9280 (by decide)]
  rfl

theorem aux9281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9281 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9281 (by decide)]
  rfl

theorem aux9282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9282 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524296) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524296) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9282 (by decide)]
  rfl

theorem aux9283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9283 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9283 (by decide)]
  rfl

theorem aux9284 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9284 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16392) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16392) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9284 (by decide)]
  rfl

theorem aux9285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9285 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9285 (by decide)]
  rfl

theorem aux9286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9286 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9286 (by decide)]
  rfl

theorem aux9287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9287 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9287 (by decide)]
  rfl

theorem aux9288 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9288 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1572865) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1572865) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9288 (by decide)]
  rfl

theorem aux9289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9289 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9289 (by decide)]
  rfl

theorem aux9290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9290 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1064961) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1064961) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9290 (by decide)]
  rfl

theorem aux9291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9291 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t B (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9291 (by decide)]
  rfl

theorem aux9292 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9292 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 1048577) ∧ Paired.Projects G t A (PairedIndex.edgeSet 1048577) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9292 (by decide)]
  rfl

theorem aux9293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9293 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t B (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9293 (by decide)]
  rfl

theorem aux9294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9294 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 540673) ∧ Paired.Projects G t A (PairedIndex.edgeSet 540673) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9294 (by decide)]
  rfl

theorem aux9295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9295 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t B (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9295 (by decide)]
  rfl

theorem aux9296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9296 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 524289) ∧ Paired.Projects G t A (PairedIndex.edgeSet 524289) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9296 (by decide)]
  rfl

theorem aux9297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9297 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9297 (by decide)]
  rfl

theorem aux9298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9298 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_11 (PairedIndex.edgeSet 16385) ∧ Paired.Projects G t A (PairedIndex.edgeSet 16385) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9298 (by decide)]
  rfl

theorem aux9329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9329 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t B (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9329 (by decide)]
  rfl

theorem aux9330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9330 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 0) ∧ Paired.Projects G t A (PairedIndex.edgeSet 0) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9330 (by decide)]
  rfl

theorem aux9331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9331 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t B (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9331 (by decide)]
  rfl

theorem aux9332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9332 ↔ Paired.Switches G t B (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 131072) ∧ Paired.Projects G t A (PairedIndex.edgeSet 131072) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9332 (by decide)]
  rfl

theorem aux9333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 9333 ↔ Paired.Switches G t A (IndexBasic.read [0, 0, 1, 0, 2, 2, 3]) pair_1 (PairedIndex.edgeSet 16384) ∧ Paired.Projects G t B (PairedIndex.edgeSet 16384) := by
  unfold v Attach102176.val Selector.valuation
  rw [Membership.selector 9333 (by decide)]
  rfl

end Section6Pilot.Assemble102176
