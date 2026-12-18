import Section6Pilot.Attach35617
import Section6Pilot.RawIndex
import Section6Pilot.TradeIndexPairs
import Section6Pilot.TradeIndexSelector
import Section6Pilot.UniqueIndex
import Section6Pilot.RevIndexFull
import Section6Pilot.RawFast
import Section6Pilot.Batch34
import PaperFour.PaletteCriticalSixBound

namespace Section6Pilot.Assemble35617
open C21 C21.Graph Finset Family IndexBasic IndexBasic.Mask35617 Attach35617 Section6Pilot.Membership
open RevIndex
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private def rest {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (k : Nat) : Prop :=
  if k < 1052 then
    if k < 962 then
      if k < 917 then
        match k with
        | 871 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,6⟩
        | 872 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 1
        | 873 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 3
        | 874 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,1⟩
        | 875 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 4
        | 876 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 6
        | 877 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,6⟩
        | 878 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 1
        | 879 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 3
        | 880 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,1⟩
        | 881 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 4
        | 882 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 6
        | 883 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,5⟩
        | 884 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 0
        | 885 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 2
        | 886 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,0⟩
        | 887 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 4
        | 888 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 5
        | 889 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,5⟩
        | 890 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 0
        | 891 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 2
        | 892 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,0⟩
        | 893 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,0⟩ 4
        | 894 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,0⟩ 5
        | 895 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,6⟩
        | 896 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 1
        | 897 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 4
        | 898 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,1⟩
        | 899 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,1⟩ 3
        | 900 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,1⟩ 6
        | 901 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,6⟩
        | 902 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 1
        | 903 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 4
        | 904 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,1⟩
        | 905 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 3
        | 906 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 6
        | 907 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,5⟩
        | 908 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,3,5⟩ 0
        | 909 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,3,5⟩ 2
        | 910 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,0⟩
        | 913 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,5⟩
        | 914 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,3,5⟩ 0
        | 915 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,3,5⟩ 2
        | 916 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,0⟩
        | _ => False
      else
        match k with
        | 917 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,0⟩ 3
        | 918 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,0⟩ 5
        | 919 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,6⟩
        | 920 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,6⟩ 1
        | 921 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,6⟩ 2
        | 922 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,1⟩
        | 923 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,2,1⟩ 4
        | 924 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,2,1⟩ 6
        | 925 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,6⟩
        | 926 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,6⟩ 1
        | 927 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,6⟩ 2
        | 928 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,1⟩
        | 929 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,1⟩ 4
        | 930 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,1⟩ 6
        | 931 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩
        | 932 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 0
        | 933 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 3
        | 934 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩
        | 935 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 4
        | 936 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 5
        | 937 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩
        | 938 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 0
        | 939 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 3
        | 940 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩
        | 941 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 4
        | 942 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 5
        | 943 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,6⟩
        | 944 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,3,6⟩ 1
        | 945 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,3,6⟩ 2
        | 946 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,1⟩
        | 947 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,1⟩ 3
        | 948 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,1⟩ 6
        | 949 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,6⟩
        | 950 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,3,6⟩ 1
        | 951 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,3,6⟩ 2
        | 952 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,1⟩
        | 953 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,1⟩ 3
        | 954 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,1⟩ 6
        | 955 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩
        | 956 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,5⟩ 0
        | 957 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,5⟩ 4
        | 958 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩
        | 959 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3
        | 960 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5
        | 961 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩
        | _ => False
    else
      if k < 1007 then
        match k with
        | 962 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 0
        | 963 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 4
        | 964 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩
        | 965 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 3
        | 966 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 5
        | 967 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,6⟩
        | 968 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,6⟩ 1
        | 969 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,6⟩ 4
        | 970 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,1⟩
        | 971 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,1⟩ 2
        | 972 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,1⟩ 6
        | 973 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,6⟩
        | 974 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,6⟩ 1
        | 975 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,6⟩ 4
        | 976 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,1⟩
        | 977 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,1⟩ 2
        | 978 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,1⟩ 6
        | 979 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,5⟩
        | 980 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,5⟩ 0
        | 981 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,5⟩ 3
        | 982 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,0⟩
        | 983 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,0⟩ 2
        | 984 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,0⟩ 5
        | 985 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,5⟩
        | 986 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,2,5⟩ 0
        | 987 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,2,5⟩ 3
        | 988 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,0⟩
        | 989 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,0⟩ 2
        | 990 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,0⟩ 5
        | 991 => TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,6⟩
        | 992 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,6⟩ 1
        | 993 => TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,6⟩ 3
        | 994 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,1⟩
        | 995 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 2
        | 996 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 6
        | 997 => TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,6⟩
        | 998 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,2,6⟩ 1
        | 999 => TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,2,6⟩ 3
        | 1000 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,1⟩
        | 1001 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,1⟩ 2
        | 1002 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,1⟩ 6
        | 1003 => TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,5⟩
        | 1004 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 0
        | 1005 => TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 4
        | 1006 => TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,0⟩
        | _ => False
      else
        match k with
        | 1007 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 2
        | 1008 => TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 5
        | 1009 => TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,5⟩
        | 1010 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,5⟩ 0
        | 1011 => TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,5⟩ 4
        | 1012 => TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,0⟩
        | 1013 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 2
        | 1014 => TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 5
        | 1015 => ordFull t A {0,2,5} {1,3,6} 4 1
        | 1016 => endFull t A B {0,2,5} {1,3,6} 4 3
        | 1017 => endC1 t B {0,2,5} {1,3,6} 4 3
        | 1018 => endC2 t A B {0,2,5} {1,3,6} 4 3 0
        | 1019 => endC2 t A B {0,2,5} {1,3,6} 4 3 2
        | 1020 => endC2 t A B {0,2,5} {1,3,6} 4 3 5
        | 1021 => False
        | 1022 => endC3b t A B {0,2,5} {1,3,6} 4 3
        | 1023 => ordFull t A {0,2,5} {1,3,6} 4 6
        | 1024 => ordFull t B {0,2,5} {1,3,6} 4 1
        | 1025 => endFull t B A {0,2,5} {1,3,6} 4 3
        | 1026 => endC1 t A {0,2,5} {1,3,6} 4 3
        | 1027 => endC2 t B A {0,2,5} {1,3,6} 4 3 0
        | 1028 => endC2 t B A {0,2,5} {1,3,6} 4 3 2
        | 1029 => endC2 t B A {0,2,5} {1,3,6} 4 3 5
        | 1030 => False
        | 1031 => endC3b t B A {0,2,5} {1,3,6} 4 3
        | 1032 => ordFull t B {0,2,5} {1,3,6} 4 6
        | 1033 => ordFull t A {1,3,6} {0,2,5} 4 0
        | 1034 => endFull t A B {1,3,6} {0,2,5} 4 2
        | 1035 => endC1 t B {1,3,6} {0,2,5} 4 2
        | 1036 => endC2 t A B {1,3,6} {0,2,5} 4 2 1
        | 1037 => endC2 t A B {1,3,6} {0,2,5} 4 2 3
        | 1038 => endC2 t A B {1,3,6} {0,2,5} 4 2 6
        | 1039 => False
        | 1040 => endC3b t A B {1,3,6} {0,2,5} 4 2
        | 1041 => ordFull t A {1,3,6} {0,2,5} 4 5
        | 1042 => ordFull t B {1,3,6} {0,2,5} 4 0
        | 1043 => endFull t B A {1,3,6} {0,2,5} 4 2
        | 1044 => endC1 t A {1,3,6} {0,2,5} 4 2
        | 1045 => endC2 t B A {1,3,6} {0,2,5} 4 2 1
        | 1046 => endC2 t B A {1,3,6} {0,2,5} 4 2 3
        | 1047 => endC2 t B A {1,3,6} {0,2,5} 4 2 6
        | 1048 => False
        | 1049 => endC3b t B A {1,3,6} {0,2,5} 4 2
        | 1050 => ordFull t B {1,3,6} {0,2,5} 4 5
        | 1051 => ordFull t A {0,2,5} {1,4,6} 3 1
        | _ => False
  else
    if k < 1141 then
      if k < 1096 then
        match k with
        | 1052 => endFull t A B {0,2,5} {1,4,6} 3 4
        | 1053 => endC1 t B {0,2,5} {1,4,6} 3 4
        | 1054 => endC2 t A B {0,2,5} {1,4,6} 3 4 0
        | 1055 => endC2 t A B {0,2,5} {1,4,6} 3 4 2
        | 1056 => endC2 t A B {0,2,5} {1,4,6} 3 4 5
        | 1057 => False
        | 1058 => endC3b t A B {0,2,5} {1,4,6} 3 4
        | 1059 => ordFull t A {0,2,5} {1,4,6} 3 6
        | 1060 => ordFull t B {0,2,5} {1,4,6} 3 1
        | 1061 => endFull t B A {0,2,5} {1,4,6} 3 4
        | 1062 => endC1 t A {0,2,5} {1,4,6} 3 4
        | 1063 => endC2 t B A {0,2,5} {1,4,6} 3 4 0
        | 1064 => endC2 t B A {0,2,5} {1,4,6} 3 4 2
        | 1065 => endC2 t B A {0,2,5} {1,4,6} 3 4 5
        | 1066 => False
        | 1067 => endC3b t B A {0,2,5} {1,4,6} 3 4
        | 1068 => ordFull t B {0,2,5} {1,4,6} 3 6
        | 1069 => ordFull t A {1,4,6} {0,2,5} 3 0
        | 1070 => endFull t A B {1,4,6} {0,2,5} 3 2
        | 1071 => endC1 t B {1,4,6} {0,2,5} 3 2
        | 1072 => endC2 t A B {1,4,6} {0,2,5} 3 2 1
        | 1073 => endC2 t A B {1,4,6} {0,2,5} 3 2 4
        | 1074 => endC2 t A B {1,4,6} {0,2,5} 3 2 6
        | 1075 => False
        | 1076 => endC3b t A B {1,4,6} {0,2,5} 3 2
        | 1077 => ordFull t A {1,4,6} {0,2,5} 3 5
        | 1078 => ordFull t B {1,4,6} {0,2,5} 3 0
        | 1079 => endFull t B A {1,4,6} {0,2,5} 3 2
        | 1080 => endC1 t A {1,4,6} {0,2,5} 3 2
        | 1081 => endC2 t B A {1,4,6} {0,2,5} 3 2 1
        | 1082 => endC2 t B A {1,4,6} {0,2,5} 3 2 4
        | 1083 => endC2 t B A {1,4,6} {0,2,5} 3 2 6
        | 1084 => False
        | 1085 => endC3b t B A {1,4,6} {0,2,5} 3 2
        | 1086 => ordFull t B {1,4,6} {0,2,5} 3 5
        | 1087 => ordFull t A {0,3,5} {1,2,6} 4 1
        | 1088 => endFull t A B {0,3,5} {1,2,6} 4 2
        | 1089 => endC1 t B {0,3,5} {1,2,6} 4 2
        | 1090 => endC2 t A B {0,3,5} {1,2,6} 4 2 0
        | 1091 => endC2 t A B {0,3,5} {1,2,6} 4 2 3
        | 1092 => endC2 t A B {0,3,5} {1,2,6} 4 2 5
        | 1093 => False
        | 1094 => endC3b t A B {0,3,5} {1,2,6} 4 2
        | 1095 => ordFull t A {0,3,5} {1,2,6} 4 6
        | _ => False
      else
        match k with
        | 1096 => ordFull t B {0,3,5} {1,2,6} 4 1
        | 1097 => endFull t B A {0,3,5} {1,2,6} 4 2
        | 1098 => endC1 t A {0,3,5} {1,2,6} 4 2
        | 1099 => endC2 t B A {0,3,5} {1,2,6} 4 2 0
        | 1100 => endC2 t B A {0,3,5} {1,2,6} 4 2 3
        | 1101 => endC2 t B A {0,3,5} {1,2,6} 4 2 5
        | 1102 => False
        | 1103 => endC3b t B A {0,3,5} {1,2,6} 4 2
        | 1104 => ordFull t B {0,3,5} {1,2,6} 4 6
        | 1105 => ordFull t A {1,2,6} {0,3,5} 4 0
        | 1106 => endFull t A B {1,2,6} {0,3,5} 4 3
        | 1107 => endC1 t B {1,2,6} {0,3,5} 4 3
        | 1108 => endC2 t A B {1,2,6} {0,3,5} 4 3 1
        | 1109 => endC2 t A B {1,2,6} {0,3,5} 4 3 2
        | 1110 => endC2 t A B {1,2,6} {0,3,5} 4 3 6
        | 1111 => False
        | 1112 => endC3b t A B {1,2,6} {0,3,5} 4 3
        | 1113 => ordFull t A {1,2,6} {0,3,5} 4 5
        | 1114 => ordFull t B {1,2,6} {0,3,5} 4 0
        | 1115 => endFull t B A {1,2,6} {0,3,5} 4 3
        | 1116 => endC1 t A {1,2,6} {0,3,5} 4 3
        | 1117 => endC2 t B A {1,2,6} {0,3,5} 4 3 1
        | 1118 => endC2 t B A {1,2,6} {0,3,5} 4 3 2
        | 1119 => endC2 t B A {1,2,6} {0,3,5} 4 3 6
        | 1120 => False
        | 1121 => endC3b t B A {1,2,6} {0,3,5} 4 3
        | 1122 => ordFull t B {1,2,6} {0,3,5} 4 5
        | 1123 => ordFull t A {0,4,5} {1,2,6} 3 1
        | 1124 => endFull t A B {0,4,5} {1,2,6} 3 2
        | 1125 => endC1 t B {0,4,5} {1,2,6} 3 2
        | 1126 => endC2 t A B {0,4,5} {1,2,6} 3 2 0
        | 1127 => endC2 t A B {0,4,5} {1,2,6} 3 2 4
        | 1128 => endC2 t A B {0,4,5} {1,2,6} 3 2 5
        | 1129 => False
        | 1130 => endC3b t A B {0,4,5} {1,2,6} 3 2
        | 1131 => ordFull t A {0,4,5} {1,2,6} 3 6
        | 1132 => ordFull t B {0,4,5} {1,2,6} 3 1
        | 1133 => endFull t B A {0,4,5} {1,2,6} 3 2
        | 1134 => endC1 t A {0,4,5} {1,2,6} 3 2
        | 1135 => endC2 t B A {0,4,5} {1,2,6} 3 2 0
        | 1136 => endC2 t B A {0,4,5} {1,2,6} 3 2 4
        | 1137 => endC2 t B A {0,4,5} {1,2,6} 3 2 5
        | 1138 => False
        | 1139 => endC3b t B A {0,4,5} {1,2,6} 3 2
        | 1140 => ordFull t B {0,4,5} {1,2,6} 3 6
        | _ => False
    else
      if k < 1186 then
        match k with
        | 1141 => ordFull t A {1,2,6} {0,4,5} 3 0
        | 1142 => endFull t A B {1,2,6} {0,4,5} 3 4
        | 1143 => endC1 t B {1,2,6} {0,4,5} 3 4
        | 1144 => endC2 t A B {1,2,6} {0,4,5} 3 4 1
        | 1145 => endC2 t A B {1,2,6} {0,4,5} 3 4 2
        | 1146 => endC2 t A B {1,2,6} {0,4,5} 3 4 6
        | 1147 => False
        | 1148 => endC3b t A B {1,2,6} {0,4,5} 3 4
        | 1149 => ordFull t A {1,2,6} {0,4,5} 3 5
        | 1150 => ordFull t B {1,2,6} {0,4,5} 3 0
        | 1151 => endFull t B A {1,2,6} {0,4,5} 3 4
        | 1152 => endC1 t A {1,2,6} {0,4,5} 3 4
        | 1153 => endC2 t B A {1,2,6} {0,4,5} 3 4 1
        | 1154 => endC2 t B A {1,2,6} {0,4,5} 3 4 2
        | 1155 => endC2 t B A {1,2,6} {0,4,5} 3 4 6
        | 1156 => False
        | 1157 => endC3b t B A {1,2,6} {0,4,5} 3 4
        | 1158 => ordFull t B {1,2,6} {0,4,5} 3 5
        | 1159 => ordFull t A {0,3,5} {1,4,6} 2 1
        | 1160 => endFull t A B {0,3,5} {1,4,6} 2 4
        | 1161 => endC1 t B {0,3,5} {1,4,6} 2 4
        | 1162 => endC2 t A B {0,3,5} {1,4,6} 2 4 0
        | 1163 => endC2 t A B {0,3,5} {1,4,6} 2 4 3
        | 1164 => endC2 t A B {0,3,5} {1,4,6} 2 4 5
        | 1165 => False
        | 1166 => endC3b t A B {0,3,5} {1,4,6} 2 4
        | 1167 => ordFull t A {0,3,5} {1,4,6} 2 6
        | 1168 => ordFull t B {0,3,5} {1,4,6} 2 1
        | 1169 => endFull t B A {0,3,5} {1,4,6} 2 4
        | 1170 => endC1 t A {0,3,5} {1,4,6} 2 4
        | 1171 => endC2 t B A {0,3,5} {1,4,6} 2 4 0
        | 1172 => endC2 t B A {0,3,5} {1,4,6} 2 4 3
        | 1173 => endC2 t B A {0,3,5} {1,4,6} 2 4 5
        | 1174 => False
        | 1175 => endC3b t B A {0,3,5} {1,4,6} 2 4
        | 1176 => ordFull t B {0,3,5} {1,4,6} 2 6
        | 1177 => ordFull t A {1,4,6} {0,3,5} 2 0
        | 1178 => endFull t A B {1,4,6} {0,3,5} 2 3
        | 1179 => endC1 t B {1,4,6} {0,3,5} 2 3
        | 1180 => endC2 t A B {1,4,6} {0,3,5} 2 3 1
        | 1181 => endC2 t A B {1,4,6} {0,3,5} 2 3 4
        | 1182 => endC2 t A B {1,4,6} {0,3,5} 2 3 6
        | 1183 => False
        | 1184 => endC3b t A B {1,4,6} {0,3,5} 2 3
        | 1185 => ordFull t A {1,4,6} {0,3,5} 2 5
        | _ => False
      else
        match k with
        | 1186 => ordFull t B {1,4,6} {0,3,5} 2 0
        | 1187 => endFull t B A {1,4,6} {0,3,5} 2 3
        | 1188 => endC1 t A {1,4,6} {0,3,5} 2 3
        | 1189 => endC2 t B A {1,4,6} {0,3,5} 2 3 1
        | 1190 => endC2 t B A {1,4,6} {0,3,5} 2 3 4
        | 1191 => endC2 t B A {1,4,6} {0,3,5} 2 3 6
        | 1192 => False
        | 1193 => endC3b t B A {1,4,6} {0,3,5} 2 3
        | 1194 => ordFull t B {1,4,6} {0,3,5} 2 5
        | 1195 => ordFull t A {0,4,5} {1,3,6} 2 1
        | 1196 => endFull t A B {0,4,5} {1,3,6} 2 3
        | 1197 => endC1 t B {0,4,5} {1,3,6} 2 3
        | 1198 => endC2 t A B {0,4,5} {1,3,6} 2 3 0
        | 1199 => endC2 t A B {0,4,5} {1,3,6} 2 3 4
        | 1200 => endC2 t A B {0,4,5} {1,3,6} 2 3 5
        | 1201 => False
        | 1202 => endC3b t A B {0,4,5} {1,3,6} 2 3
        | 1203 => ordFull t A {0,4,5} {1,3,6} 2 6
        | 1204 => ordFull t B {0,4,5} {1,3,6} 2 1
        | 1205 => endFull t B A {0,4,5} {1,3,6} 2 3
        | 1206 => endC1 t A {0,4,5} {1,3,6} 2 3
        | 1207 => endC2 t B A {0,4,5} {1,3,6} 2 3 0
        | 1208 => endC2 t B A {0,4,5} {1,3,6} 2 3 4
        | 1209 => endC2 t B A {0,4,5} {1,3,6} 2 3 5
        | 1210 => False
        | 1211 => endC3b t B A {0,4,5} {1,3,6} 2 3
        | 1212 => ordFull t B {0,4,5} {1,3,6} 2 6
        | 1213 => ordFull t A {1,3,6} {0,4,5} 2 0
        | 1214 => endFull t A B {1,3,6} {0,4,5} 2 4
        | 1215 => endC1 t B {1,3,6} {0,4,5} 2 4
        | 1216 => endC2 t A B {1,3,6} {0,4,5} 2 4 1
        | 1217 => endC2 t A B {1,3,6} {0,4,5} 2 4 3
        | 1218 => endC2 t A B {1,3,6} {0,4,5} 2 4 6
        | 1219 => False
        | 1220 => endC3b t A B {1,3,6} {0,4,5} 2 4
        | 1221 => ordFull t A {1,3,6} {0,4,5} 2 5
        | 1222 => ordFull t B {1,3,6} {0,4,5} 2 0
        | 1223 => endFull t B A {1,3,6} {0,4,5} 2 4
        | 1224 => endC1 t A {1,3,6} {0,4,5} 2 4
        | 1225 => endC2 t B A {1,3,6} {0,4,5} 2 4 1
        | 1226 => endC2 t B A {1,3,6} {0,4,5} 2 4 3
        | 1227 => endC2 t B A {1,3,6} {0,4,5} 2 4 6
        | 1228 => False
        | 1229 => endC3b t B A {1,3,6} {0,4,5} 2 4
        | 1230 => ordFull t B {1,3,6} {0,4,5} 2 5
        | _ => False

private def v {G : Graph} {T : Finset (Fin G.n)} (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) :=
  Attach35617.val t A B (rest t A B)

private theorem litBoth {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 187) (hid : (if rev then 187 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (U W : Finset V) (ok : matchesPair w U W) :
    v t A B id ↔ both t (if rev then B else A) U W := by
  have hlen : 187 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach35617.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookup (ws := ws) hi' w hw U W ok)

private theorem litSingle {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 187) (hid : (if rev then 187 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (Y : Finset V) (ok : matchesSingle w Y) :
    v t A B id ↔ single t (if rev then B else A) Y := by
  have hlen : 187 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach35617.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupSingle (ws := ws) hi' w hw Y ok)

private theorem litTriple {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (hi : i < 187) (hid : (if rev then 187 else 0) + i + 1 = id)
    (w : Word) (hw : ws[i]? = some w)
    (X P Z : Finset V) (ok : matchesTriple w X P Z) :
    v t A B id ↔ triple t (if rev then B else A) X P Z := by
  have hlen : 187 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach35617.val Selector.valuation
  cases rev
  · simpa using (Membership.left (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)
  · simpa [hlen] using (Membership.right (ps := ps) (a := family G t A) (b := family G t B)
      (aux := Selector.aux t A B lookup (rest t A B)) i hi').trans (RevIndex.lookupTriple (ws := ws) hi' w hw X P Z ok)

private theorem litPat {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (P : Partition) (hi : i < 187)
    (hid : (if rev then 187 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : blocks (IndexBasic.read w) = P) :
    v t A B id ↔ P ∈ (if rev then family G t B else family G t A) := by
  have hlen : 187 = ps.length := matched.1
  have hi' : i < ps.length := hlen ▸ hi
  subst hid
  unfold v Attach35617.val Selector.valuation
  rw [show (if rev then 187 else 0) = (if rev then ps.length else 0) by cases rev <;> simp [hlen]]
  exact RawIndex.literalWord rev i w P hi' hw eq

private theorem litPatEq {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (rev : Bool) (i id : Nat) (w : Word) (g : V → C) (hi : i < 187)
    (hid : (if rev then 187 else 0) + i + 1 = id)
    (hw : ws[i]? = some w) (eq : ∀ a b : V, IndexBasic.read w a = IndexBasic.read w b ↔ g a = g b) :
    v t A B id ↔ blocks g ∈ (if rev then family G t B else family G t A) :=
  litPat rev i id w (blocks g) hi hid hw (RawFast.eq_blocks eq)

private theorem outA {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t A) : v t A B (0 + k + 1) := by
  unfold v Attach35617.val Selector.valuation
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

private theorem outB {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (k : Nat) (hk : k < ps.length) (hm : ps[k] ∈ family G t B) : v t A B (187 + k + 1) := by
  unfold v Attach35617.val Selector.valuation
  have hlen : 187 = ps.length := matched.1
  rw [hlen]; exact (Membership.right k hk).mpr hm

private theorem aux871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 871 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,4,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 871 (by decide)]
  rfl

private theorem aux872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 872 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 872 (by decide)]
  rfl

private theorem aux873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 873 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,4,6⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 873 (by decide)]
  rfl

private theorem aux874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 874 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,3,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 874 (by decide)]
  rfl

private theorem aux875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 875 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 875 (by decide)]
  rfl

private theorem aux876 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 876 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,3,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 876 (by decide)]
  rfl

private theorem aux877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 877 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,4,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 877 (by decide)]
  rfl

private theorem aux878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 878 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 878 (by decide)]
  rfl

private theorem aux879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 879 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,4,6⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 879 (by decide)]
  rfl

private theorem aux880 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 880 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,3,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 880 (by decide)]
  rfl

private theorem aux881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 881 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 881 (by decide)]
  rfl

private theorem aux882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 882 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,3,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 882 (by decide)]
  rfl

private theorem aux883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 883 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,4,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 883 (by decide)]
  rfl

private theorem aux884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 884 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 884 (by decide)]
  rfl

private theorem aux885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 885 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,4,5⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 885 (by decide)]
  rfl

private theorem aux886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 886 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,2,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 886 (by decide)]
  rfl

private theorem aux887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 887 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 887 (by decide)]
  rfl

private theorem aux888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 888 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,2,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 888 (by decide)]
  rfl

private theorem aux889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 889 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,4,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 889 (by decide)]
  rfl

private theorem aux890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 890 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 890 (by decide)]
  rfl

private theorem aux891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 891 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,4,5⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 891 (by decide)]
  rfl

private theorem aux892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 892 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,2,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 892 (by decide)]
  rfl

private theorem aux893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 893 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,0⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 893 (by decide)]
  rfl

private theorem aux894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 894 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,2,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 894 (by decide)]
  rfl

private theorem aux895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 895 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,3,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 895 (by decide)]
  rfl

private theorem aux896 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 896 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 896 (by decide)]
  rfl

private theorem aux897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 897 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,3,6⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 897 (by decide)]
  rfl

private theorem aux898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 898 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,4,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 898 (by decide)]
  rfl

private theorem aux899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 899 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,1⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 899 (by decide)]
  rfl

private theorem aux900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 900 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,4,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 900 (by decide)]
  rfl

private theorem aux901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 901 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,3,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 901 (by decide)]
  rfl

private theorem aux902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 902 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 902 (by decide)]
  rfl

private theorem aux903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 903 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,3,6⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 903 (by decide)]
  rfl

private theorem aux904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 904 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,4,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 904 (by decide)]
  rfl

private theorem aux905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 905 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 905 (by decide)]
  rfl

private theorem aux906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 906 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,4,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 906 (by decide)]
  rfl

private theorem aux907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 907 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,0,3,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 907 (by decide)]
  rfl

private theorem aux908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 908 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,3,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 908 (by decide)]
  rfl

private theorem aux909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 909 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,0,3,5⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 909 (by decide)]
  rfl

private theorem aux910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 910 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,2,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 910 (by decide)]
  rfl

private theorem aux913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 913 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,0,3,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 913 (by decide)]
  rfl

private theorem aux914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 914 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,3,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 914 (by decide)]
  rfl

private theorem aux915 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 915 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,0,3,5⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 915 (by decide)]
  rfl

private theorem aux916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 916 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,2,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 916 (by decide)]
  rfl

private theorem aux917 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 917 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,0⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 917 (by decide)]
  rfl

private theorem aux918 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 918 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,2,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 918 (by decide)]
  rfl

private theorem aux919 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 919 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,4,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 919 (by decide)]
  rfl

private theorem aux920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 920 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 920 (by decide)]
  rfl

private theorem aux921 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 921 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,4,6⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 921 (by decide)]
  rfl

private theorem aux922 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 922 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,6,2,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 922 (by decide)]
  rfl

private theorem aux923 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 923 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,2,1⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 923 (by decide)]
  rfl

private theorem aux924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 924 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,6,2,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 924 (by decide)]
  rfl

private theorem aux925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 925 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,4,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 925 (by decide)]
  rfl

private theorem aux926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 926 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 926 (by decide)]
  rfl

private theorem aux927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 927 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,4,6⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 927 (by decide)]
  rfl

private theorem aux928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 928 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,6,2,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 928 (by decide)]
  rfl

private theorem aux929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 929 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,1⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 929 (by decide)]
  rfl

private theorem aux930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 930 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,6,2,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 930 (by decide)]
  rfl

private theorem aux931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 931 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,4,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 931 (by decide)]
  rfl

private theorem aux932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 932 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 932 (by decide)]
  rfl

private theorem aux933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 933 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,4,5⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 933 (by decide)]
  rfl

private theorem aux934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 934 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,5,3,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 934 (by decide)]
  rfl

private theorem aux935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 935 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 935 (by decide)]
  rfl

private theorem aux936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 936 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,5,3,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 936 (by decide)]
  rfl

private theorem aux937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 937 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,4,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 937 (by decide)]
  rfl

private theorem aux938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 938 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 938 (by decide)]
  rfl

private theorem aux939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 939 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,4,5⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 939 (by decide)]
  rfl

private theorem aux940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 940 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,5,3,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 940 (by decide)]
  rfl

private theorem aux941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 941 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 941 (by decide)]
  rfl

private theorem aux942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 942 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,5,3,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 942 (by decide)]
  rfl

private theorem aux943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 943 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,1,3,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 943 (by decide)]
  rfl

private theorem aux944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 944 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,3,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 944 (by decide)]
  rfl

private theorem aux945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 945 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,1,3,6⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 945 (by decide)]
  rfl

private theorem aux946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 946 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,6,2,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 946 (by decide)]
  rfl

private theorem aux947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 947 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,1⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 947 (by decide)]
  rfl

private theorem aux948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 948 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,6,2,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 948 (by decide)]
  rfl

private theorem aux949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 949 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,1,3,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 949 (by decide)]
  rfl

private theorem aux950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 950 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,3,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 950 (by decide)]
  rfl

private theorem aux951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 951 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,1,3,6⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 951 (by decide)]
  rfl

private theorem aux952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 952 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,6,2,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 952 (by decide)]
  rfl

private theorem aux953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 953 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,1⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 953 (by decide)]
  rfl

private theorem aux954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 954 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,6,2,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 954 (by decide)]
  rfl

private theorem aux955 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 955 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,3,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 955 (by decide)]
  rfl

private theorem aux956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 956 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 956 (by decide)]
  rfl

private theorem aux957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 957 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,3,5⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 957 (by decide)]
  rfl

private theorem aux958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 958 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,5,4,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 958 (by decide)]
  rfl

private theorem aux959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 959 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 959 (by decide)]
  rfl

private theorem aux960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 960 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 960 (by decide)]
  rfl

private theorem aux961 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 961 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,3,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 961 (by decide)]
  rfl

private theorem aux962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 962 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 962 (by decide)]
  rfl

private theorem aux963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 963 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,3,5⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 963 (by decide)]
  rfl

private theorem aux964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 964 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,5,4,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 964 (by decide)]
  rfl

private theorem aux965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 965 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 965 (by decide)]
  rfl

private theorem aux966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 966 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,5,4,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 966 (by decide)]
  rfl

private theorem aux967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 967 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,1,2,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 967 (by decide)]
  rfl

private theorem aux968 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 968 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 968 (by decide)]
  rfl

private theorem aux969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 969 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,1,2,6⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 969 (by decide)]
  rfl

private theorem aux970 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 970 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,4,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 970 (by decide)]
  rfl

private theorem aux971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 971 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,1⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 971 (by decide)]
  rfl

private theorem aux972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 972 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,4,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 972 (by decide)]
  rfl

private theorem aux973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 973 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,1,2,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 973 (by decide)]
  rfl

private theorem aux974 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 974 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 974 (by decide)]
  rfl

private theorem aux975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 975 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,1,2,6⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 975 (by decide)]
  rfl

private theorem aux976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 976 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,4,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 976 (by decide)]
  rfl

private theorem aux977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 977 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,1⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 977 (by decide)]
  rfl

private theorem aux978 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 978 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,4,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 978 (by decide)]
  rfl

private theorem aux979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 979 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,0,2,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 979 (by decide)]
  rfl

private theorem aux980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 980 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 980 (by decide)]
  rfl

private theorem aux981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 981 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,0,2,5⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 981 (by decide)]
  rfl

private theorem aux982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 982 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,3,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 982 (by decide)]
  rfl

private theorem aux983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 983 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,0⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 983 (by decide)]
  rfl

private theorem aux984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 984 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,3,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 984 (by decide)]
  rfl

private theorem aux985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 985 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,0,2,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 985 (by decide)]
  rfl

private theorem aux986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 986 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,2,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 986 (by decide)]
  rfl

private theorem aux987 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 987 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,0,2,5⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 987 (by decide)]
  rfl

private theorem aux988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 988 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,3,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 988 (by decide)]
  rfl

private theorem aux989 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 989 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,0⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 989 (by decide)]
  rfl

private theorem aux990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 990 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,3,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 990 (by decide)]
  rfl

private theorem aux991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 991 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨3,1,2,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 991 (by decide)]
  rfl

private theorem aux992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 992 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 992 (by decide)]
  rfl

private theorem aux993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 993 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨3,1,2,6⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 993 (by decide)]
  rfl

private theorem aux994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 994 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,6,3,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 994 (by decide)]
  rfl

private theorem aux995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 995 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 995 (by decide)]
  rfl

private theorem aux996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 996 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,6,3,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 996 (by decide)]
  rfl

private theorem aux997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 997 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨3,1,2,6⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 997 (by decide)]
  rfl

private theorem aux998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 998 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,2,6⟩ 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 998 (by decide)]
  rfl

private theorem aux999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 999 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨3,1,2,6⟩ 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 999 (by decide)]
  rfl

private theorem aux1000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1000 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,6,3,1⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1000 (by decide)]
  rfl

private theorem aux1001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1001 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,1⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1001 (by decide)]
  rfl

private theorem aux1002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1002 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,6,3,1⟩ 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1002 (by decide)]
  rfl

private theorem aux1003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1003 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨4,0,2,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1003 (by decide)]
  rfl

private theorem aux1004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1004 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1004 (by decide)]
  rfl

private theorem aux1005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1005 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨4,0,2,5⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1005 (by decide)]
  rfl

private theorem aux1006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1006 ↔ TradeIndex.Chosen (family G t A) (family G t B) ⟨2,5,4,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1006 (by decide)]
  rfl

private theorem aux1007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1007 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1007 (by decide)]
  rfl

private theorem aux1008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1008 ↔ TradeIndex.Arm (family G t A) (family G t B) ⟨2,5,4,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1008 (by decide)]
  rfl

private theorem aux1009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1009 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨4,0,2,5⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1009 (by decide)]
  rfl

private theorem aux1010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1010 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,5⟩ 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1010 (by decide)]
  rfl

private theorem aux1011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1011 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨4,0,2,5⟩ 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1011 (by decide)]
  rfl

private theorem aux1012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1012 ↔ TradeIndex.Chosen (family G t B) (family G t A) ⟨2,5,4,0⟩ := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1012 (by decide)]
  rfl

private theorem aux1013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1013 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1013 (by decide)]
  rfl

private theorem aux1014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1014 ↔ TradeIndex.Arm (family G t B) (family G t A) ⟨2,5,4,0⟩ 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1014 (by decide)]
  rfl

private theorem aux1015 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1015 ↔ ordFull t A {0,2,5} {1,3,6} 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1015 (by decide)]
  rfl

private theorem aux1016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1016 ↔ endFull t A B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1016 (by decide)]
  rfl

private theorem aux1017 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1017 ↔ endC1 t B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1017 (by decide)]
  rfl

private theorem aux1018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1018 ↔ endC2 t A B {0,2,5} {1,3,6} 4 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1018 (by decide)]
  rfl

private theorem aux1019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1019 ↔ endC2 t A B {0,2,5} {1,3,6} 4 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1019 (by decide)]
  rfl

private theorem aux1020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1020 ↔ endC2 t A B {0,2,5} {1,3,6} 4 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1020 (by decide)]
  rfl

private theorem aux1021 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1021 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1021 (by decide)]
  rfl

private theorem aux1022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1022 ↔ endC3b t A B {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1022 (by decide)]
  rfl

private theorem aux1023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1023 ↔ ordFull t A {0,2,5} {1,3,6} 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1023 (by decide)]
  rfl

private theorem aux1024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1024 ↔ ordFull t B {0,2,5} {1,3,6} 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1024 (by decide)]
  rfl

private theorem aux1025 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1025 ↔ endFull t B A {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1025 (by decide)]
  rfl

private theorem aux1026 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1026 ↔ endC1 t A {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1026 (by decide)]
  rfl

private theorem aux1027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1027 ↔ endC2 t B A {0,2,5} {1,3,6} 4 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1027 (by decide)]
  rfl

private theorem aux1028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1028 ↔ endC2 t B A {0,2,5} {1,3,6} 4 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1028 (by decide)]
  rfl

private theorem aux1029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1029 ↔ endC2 t B A {0,2,5} {1,3,6} 4 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1029 (by decide)]
  rfl

private theorem aux1030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1030 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1030 (by decide)]
  rfl

private theorem aux1031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1031 ↔ endC3b t B A {0,2,5} {1,3,6} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1031 (by decide)]
  rfl

private theorem aux1032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1032 ↔ ordFull t B {0,2,5} {1,3,6} 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1032 (by decide)]
  rfl

private theorem aux1033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1033 ↔ ordFull t A {1,3,6} {0,2,5} 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1033 (by decide)]
  rfl

private theorem aux1034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1034 ↔ endFull t A B {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1034 (by decide)]
  rfl

private theorem aux1035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1035 ↔ endC1 t B {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1035 (by decide)]
  rfl

private theorem aux1036 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1036 ↔ endC2 t A B {1,3,6} {0,2,5} 4 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1036 (by decide)]
  rfl

private theorem aux1037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1037 ↔ endC2 t A B {1,3,6} {0,2,5} 4 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1037 (by decide)]
  rfl

private theorem aux1038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1038 ↔ endC2 t A B {1,3,6} {0,2,5} 4 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1038 (by decide)]
  rfl

private theorem aux1039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1039 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1039 (by decide)]
  rfl

private theorem aux1040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1040 ↔ endC3b t A B {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1040 (by decide)]
  rfl

private theorem aux1041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1041 ↔ ordFull t A {1,3,6} {0,2,5} 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1041 (by decide)]
  rfl

private theorem aux1042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1042 ↔ ordFull t B {1,3,6} {0,2,5} 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1042 (by decide)]
  rfl

private theorem aux1043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1043 ↔ endFull t B A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1043 (by decide)]
  rfl

private theorem aux1044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1044 ↔ endC1 t A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1044 (by decide)]
  rfl

private theorem aux1045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1045 ↔ endC2 t B A {1,3,6} {0,2,5} 4 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1045 (by decide)]
  rfl

private theorem aux1046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1046 ↔ endC2 t B A {1,3,6} {0,2,5} 4 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1046 (by decide)]
  rfl

private theorem aux1047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1047 ↔ endC2 t B A {1,3,6} {0,2,5} 4 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1047 (by decide)]
  rfl

private theorem aux1048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1048 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1048 (by decide)]
  rfl

private theorem aux1049 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1049 ↔ endC3b t B A {1,3,6} {0,2,5} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1049 (by decide)]
  rfl

private theorem aux1050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1050 ↔ ordFull t B {1,3,6} {0,2,5} 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1050 (by decide)]
  rfl

private theorem aux1051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1051 ↔ ordFull t A {0,2,5} {1,4,6} 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1051 (by decide)]
  rfl

private theorem aux1052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1052 ↔ endFull t A B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1052 (by decide)]
  rfl

private theorem aux1053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1053 ↔ endC1 t B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1053 (by decide)]
  rfl

private theorem aux1054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1054 ↔ endC2 t A B {0,2,5} {1,4,6} 3 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1054 (by decide)]
  rfl

private theorem aux1055 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1055 ↔ endC2 t A B {0,2,5} {1,4,6} 3 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1055 (by decide)]
  rfl

private theorem aux1056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1056 ↔ endC2 t A B {0,2,5} {1,4,6} 3 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1056 (by decide)]
  rfl

private theorem aux1057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1057 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1057 (by decide)]
  rfl

private theorem aux1058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1058 ↔ endC3b t A B {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1058 (by decide)]
  rfl

private theorem aux1059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1059 ↔ ordFull t A {0,2,5} {1,4,6} 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1059 (by decide)]
  rfl

private theorem aux1060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1060 ↔ ordFull t B {0,2,5} {1,4,6} 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1060 (by decide)]
  rfl

private theorem aux1061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1061 ↔ endFull t B A {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1061 (by decide)]
  rfl

private theorem aux1062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1062 ↔ endC1 t A {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1062 (by decide)]
  rfl

private theorem aux1063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1063 ↔ endC2 t B A {0,2,5} {1,4,6} 3 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1063 (by decide)]
  rfl

private theorem aux1064 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1064 ↔ endC2 t B A {0,2,5} {1,4,6} 3 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1064 (by decide)]
  rfl

private theorem aux1065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1065 ↔ endC2 t B A {0,2,5} {1,4,6} 3 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1065 (by decide)]
  rfl

private theorem aux1066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1066 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1066 (by decide)]
  rfl

private theorem aux1067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1067 ↔ endC3b t B A {0,2,5} {1,4,6} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1067 (by decide)]
  rfl

private theorem aux1068 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1068 ↔ ordFull t B {0,2,5} {1,4,6} 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1068 (by decide)]
  rfl

private theorem aux1069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1069 ↔ ordFull t A {1,4,6} {0,2,5} 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1069 (by decide)]
  rfl

private theorem aux1070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1070 ↔ endFull t A B {1,4,6} {0,2,5} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1070 (by decide)]
  rfl

private theorem aux1071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1071 ↔ endC1 t B {1,4,6} {0,2,5} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1071 (by decide)]
  rfl

private theorem aux1072 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1072 ↔ endC2 t A B {1,4,6} {0,2,5} 3 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1072 (by decide)]
  rfl

private theorem aux1073 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1073 ↔ endC2 t A B {1,4,6} {0,2,5} 3 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1073 (by decide)]
  rfl

private theorem aux1074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1074 ↔ endC2 t A B {1,4,6} {0,2,5} 3 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1074 (by decide)]
  rfl

private theorem aux1075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1075 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1075 (by decide)]
  rfl

private theorem aux1076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1076 ↔ endC3b t A B {1,4,6} {0,2,5} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1076 (by decide)]
  rfl

private theorem aux1077 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1077 ↔ ordFull t A {1,4,6} {0,2,5} 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1077 (by decide)]
  rfl

private theorem aux1078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1078 ↔ ordFull t B {1,4,6} {0,2,5} 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1078 (by decide)]
  rfl

private theorem aux1079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1079 ↔ endFull t B A {1,4,6} {0,2,5} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1079 (by decide)]
  rfl

private theorem aux1080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1080 ↔ endC1 t A {1,4,6} {0,2,5} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1080 (by decide)]
  rfl

private theorem aux1081 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1081 ↔ endC2 t B A {1,4,6} {0,2,5} 3 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1081 (by decide)]
  rfl

private theorem aux1082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1082 ↔ endC2 t B A {1,4,6} {0,2,5} 3 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1082 (by decide)]
  rfl

private theorem aux1083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1083 ↔ endC2 t B A {1,4,6} {0,2,5} 3 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1083 (by decide)]
  rfl

private theorem aux1084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1084 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1084 (by decide)]
  rfl

private theorem aux1085 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1085 ↔ endC3b t B A {1,4,6} {0,2,5} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1085 (by decide)]
  rfl

private theorem aux1086 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1086 ↔ ordFull t B {1,4,6} {0,2,5} 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1086 (by decide)]
  rfl

private theorem aux1087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1087 ↔ ordFull t A {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1087 (by decide)]
  rfl

private theorem aux1088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1088 ↔ endFull t A B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1088 (by decide)]
  rfl

private theorem aux1089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1089 ↔ endC1 t B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1089 (by decide)]
  rfl

private theorem aux1090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1090 ↔ endC2 t A B {0,3,5} {1,2,6} 4 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1090 (by decide)]
  rfl

private theorem aux1091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1091 ↔ endC2 t A B {0,3,5} {1,2,6} 4 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1091 (by decide)]
  rfl

private theorem aux1092 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1092 ↔ endC2 t A B {0,3,5} {1,2,6} 4 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1092 (by decide)]
  rfl

private theorem aux1093 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1093 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1093 (by decide)]
  rfl

private theorem aux1094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1094 ↔ endC3b t A B {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1094 (by decide)]
  rfl

private theorem aux1095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1095 ↔ ordFull t A {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1095 (by decide)]
  rfl

private theorem aux1096 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1096 ↔ ordFull t B {0,3,5} {1,2,6} 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1096 (by decide)]
  rfl

private theorem aux1097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1097 ↔ endFull t B A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1097 (by decide)]
  rfl

private theorem aux1098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1098 ↔ endC1 t A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1098 (by decide)]
  rfl

private theorem aux1099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1099 ↔ endC2 t B A {0,3,5} {1,2,6} 4 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1099 (by decide)]
  rfl

private theorem aux1100 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1100 ↔ endC2 t B A {0,3,5} {1,2,6} 4 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1100 (by decide)]
  rfl

private theorem aux1101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1101 ↔ endC2 t B A {0,3,5} {1,2,6} 4 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1101 (by decide)]
  rfl

private theorem aux1102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1102 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1102 (by decide)]
  rfl

private theorem aux1103 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1103 ↔ endC3b t B A {0,3,5} {1,2,6} 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1103 (by decide)]
  rfl

private theorem aux1104 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1104 ↔ ordFull t B {0,3,5} {1,2,6} 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1104 (by decide)]
  rfl

private theorem aux1105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1105 ↔ ordFull t A {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1105 (by decide)]
  rfl

private theorem aux1106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1106 ↔ endFull t A B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1106 (by decide)]
  rfl

private theorem aux1107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1107 ↔ endC1 t B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1107 (by decide)]
  rfl

private theorem aux1108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1108 ↔ endC2 t A B {1,2,6} {0,3,5} 4 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1108 (by decide)]
  rfl

private theorem aux1109 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1109 ↔ endC2 t A B {1,2,6} {0,3,5} 4 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1109 (by decide)]
  rfl

private theorem aux1110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1110 ↔ endC2 t A B {1,2,6} {0,3,5} 4 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1110 (by decide)]
  rfl

private theorem aux1111 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1111 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1111 (by decide)]
  rfl

private theorem aux1112 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1112 ↔ endC3b t A B {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1112 (by decide)]
  rfl

private theorem aux1113 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1113 ↔ ordFull t A {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1113 (by decide)]
  rfl

private theorem aux1114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1114 ↔ ordFull t B {1,2,6} {0,3,5} 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1114 (by decide)]
  rfl

private theorem aux1115 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1115 ↔ endFull t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1115 (by decide)]
  rfl

private theorem aux1116 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1116 ↔ endC1 t A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1116 (by decide)]
  rfl

private theorem aux1117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1117 ↔ endC2 t B A {1,2,6} {0,3,5} 4 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1117 (by decide)]
  rfl

private theorem aux1118 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1118 ↔ endC2 t B A {1,2,6} {0,3,5} 4 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1118 (by decide)]
  rfl

private theorem aux1119 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1119 ↔ endC2 t B A {1,2,6} {0,3,5} 4 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1119 (by decide)]
  rfl

private theorem aux1120 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1120 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1120 (by decide)]
  rfl

private theorem aux1121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1121 ↔ endC3b t B A {1,2,6} {0,3,5} 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1121 (by decide)]
  rfl

private theorem aux1122 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1122 ↔ ordFull t B {1,2,6} {0,3,5} 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1122 (by decide)]
  rfl

private theorem aux1123 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1123 ↔ ordFull t A {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1123 (by decide)]
  rfl

private theorem aux1124 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1124 ↔ endFull t A B {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1124 (by decide)]
  rfl

private theorem aux1125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1125 ↔ endC1 t B {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1125 (by decide)]
  rfl

private theorem aux1126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1126 ↔ endC2 t A B {0,4,5} {1,2,6} 3 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1126 (by decide)]
  rfl

private theorem aux1127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1127 ↔ endC2 t A B {0,4,5} {1,2,6} 3 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1127 (by decide)]
  rfl

private theorem aux1128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1128 ↔ endC2 t A B {0,4,5} {1,2,6} 3 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1128 (by decide)]
  rfl

private theorem aux1129 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1129 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1129 (by decide)]
  rfl

private theorem aux1130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1130 ↔ endC3b t A B {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1130 (by decide)]
  rfl

private theorem aux1131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1131 ↔ ordFull t A {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1131 (by decide)]
  rfl

private theorem aux1132 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1132 ↔ ordFull t B {0,4,5} {1,2,6} 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1132 (by decide)]
  rfl

private theorem aux1133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1133 ↔ endFull t B A {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1133 (by decide)]
  rfl

private theorem aux1134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1134 ↔ endC1 t A {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1134 (by decide)]
  rfl

private theorem aux1135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1135 ↔ endC2 t B A {0,4,5} {1,2,6} 3 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1135 (by decide)]
  rfl

private theorem aux1136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1136 ↔ endC2 t B A {0,4,5} {1,2,6} 3 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1136 (by decide)]
  rfl

private theorem aux1137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1137 ↔ endC2 t B A {0,4,5} {1,2,6} 3 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1137 (by decide)]
  rfl

private theorem aux1138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1138 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1138 (by decide)]
  rfl

private theorem aux1139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1139 ↔ endC3b t B A {0,4,5} {1,2,6} 3 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1139 (by decide)]
  rfl

private theorem aux1140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1140 ↔ ordFull t B {0,4,5} {1,2,6} 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1140 (by decide)]
  rfl

private theorem aux1141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1141 ↔ ordFull t A {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1141 (by decide)]
  rfl

private theorem aux1142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1142 ↔ endFull t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1142 (by decide)]
  rfl

private theorem aux1143 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1143 ↔ endC1 t B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1143 (by decide)]
  rfl

private theorem aux1144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1144 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1144 (by decide)]
  rfl

private theorem aux1145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1145 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1145 (by decide)]
  rfl

private theorem aux1146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1146 ↔ endC2 t A B {1,2,6} {0,4,5} 3 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1146 (by decide)]
  rfl

private theorem aux1147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1147 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1147 (by decide)]
  rfl

private theorem aux1148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1148 ↔ endC3b t A B {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1148 (by decide)]
  rfl

private theorem aux1149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1149 ↔ ordFull t A {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1149 (by decide)]
  rfl

private theorem aux1150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1150 ↔ ordFull t B {1,2,6} {0,4,5} 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1150 (by decide)]
  rfl

private theorem aux1151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1151 ↔ endFull t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1151 (by decide)]
  rfl

private theorem aux1152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1152 ↔ endC1 t A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1152 (by decide)]
  rfl

private theorem aux1153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1153 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1153 (by decide)]
  rfl

private theorem aux1154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1154 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 2 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1154 (by decide)]
  rfl

private theorem aux1155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1155 ↔ endC2 t B A {1,2,6} {0,4,5} 3 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1155 (by decide)]
  rfl

private theorem aux1156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1156 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1156 (by decide)]
  rfl

private theorem aux1157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1157 ↔ endC3b t B A {1,2,6} {0,4,5} 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1157 (by decide)]
  rfl

private theorem aux1158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1158 ↔ ordFull t B {1,2,6} {0,4,5} 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1158 (by decide)]
  rfl

private theorem aux1159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1159 ↔ ordFull t A {0,3,5} {1,4,6} 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1159 (by decide)]
  rfl

private theorem aux1160 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1160 ↔ endFull t A B {0,3,5} {1,4,6} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1160 (by decide)]
  rfl

private theorem aux1161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1161 ↔ endC1 t B {0,3,5} {1,4,6} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1161 (by decide)]
  rfl

private theorem aux1162 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1162 ↔ endC2 t A B {0,3,5} {1,4,6} 2 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1162 (by decide)]
  rfl

private theorem aux1163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1163 ↔ endC2 t A B {0,3,5} {1,4,6} 2 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1163 (by decide)]
  rfl

private theorem aux1164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1164 ↔ endC2 t A B {0,3,5} {1,4,6} 2 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1164 (by decide)]
  rfl

private theorem aux1165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1165 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1165 (by decide)]
  rfl

private theorem aux1166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1166 ↔ endC3b t A B {0,3,5} {1,4,6} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1166 (by decide)]
  rfl

private theorem aux1167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1167 ↔ ordFull t A {0,3,5} {1,4,6} 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1167 (by decide)]
  rfl

private theorem aux1168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1168 ↔ ordFull t B {0,3,5} {1,4,6} 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1168 (by decide)]
  rfl

private theorem aux1169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1169 ↔ endFull t B A {0,3,5} {1,4,6} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1169 (by decide)]
  rfl

private theorem aux1170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1170 ↔ endC1 t A {0,3,5} {1,4,6} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1170 (by decide)]
  rfl

private theorem aux1171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1171 ↔ endC2 t B A {0,3,5} {1,4,6} 2 4 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1171 (by decide)]
  rfl

private theorem aux1172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1172 ↔ endC2 t B A {0,3,5} {1,4,6} 2 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1172 (by decide)]
  rfl

private theorem aux1173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1173 ↔ endC2 t B A {0,3,5} {1,4,6} 2 4 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1173 (by decide)]
  rfl

private theorem aux1174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1174 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1174 (by decide)]
  rfl

private theorem aux1175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1175 ↔ endC3b t B A {0,3,5} {1,4,6} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1175 (by decide)]
  rfl

private theorem aux1176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1176 ↔ ordFull t B {0,3,5} {1,4,6} 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1176 (by decide)]
  rfl

private theorem aux1177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1177 ↔ ordFull t A {1,4,6} {0,3,5} 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1177 (by decide)]
  rfl

private theorem aux1178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1178 ↔ endFull t A B {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1178 (by decide)]
  rfl

private theorem aux1179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1179 ↔ endC1 t B {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1179 (by decide)]
  rfl

private theorem aux1180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1180 ↔ endC2 t A B {1,4,6} {0,3,5} 2 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1180 (by decide)]
  rfl

private theorem aux1181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1181 ↔ endC2 t A B {1,4,6} {0,3,5} 2 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1181 (by decide)]
  rfl

private theorem aux1182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1182 ↔ endC2 t A B {1,4,6} {0,3,5} 2 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1182 (by decide)]
  rfl

private theorem aux1183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1183 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1183 (by decide)]
  rfl

private theorem aux1184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1184 ↔ endC3b t A B {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1184 (by decide)]
  rfl

private theorem aux1185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1185 ↔ ordFull t A {1,4,6} {0,3,5} 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1185 (by decide)]
  rfl

private theorem aux1186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1186 ↔ ordFull t B {1,4,6} {0,3,5} 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1186 (by decide)]
  rfl

private theorem aux1187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1187 ↔ endFull t B A {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1187 (by decide)]
  rfl

private theorem aux1188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1188 ↔ endC1 t A {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1188 (by decide)]
  rfl

private theorem aux1189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1189 ↔ endC2 t B A {1,4,6} {0,3,5} 2 3 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1189 (by decide)]
  rfl

private theorem aux1190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1190 ↔ endC2 t B A {1,4,6} {0,3,5} 2 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1190 (by decide)]
  rfl

private theorem aux1191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1191 ↔ endC2 t B A {1,4,6} {0,3,5} 2 3 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1191 (by decide)]
  rfl

private theorem aux1192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1192 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1192 (by decide)]
  rfl

private theorem aux1193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1193 ↔ endC3b t B A {1,4,6} {0,3,5} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1193 (by decide)]
  rfl

private theorem aux1194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1194 ↔ ordFull t B {1,4,6} {0,3,5} 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1194 (by decide)]
  rfl

private theorem aux1195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1195 ↔ ordFull t A {0,4,5} {1,3,6} 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1195 (by decide)]
  rfl

private theorem aux1196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1196 ↔ endFull t A B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1196 (by decide)]
  rfl

private theorem aux1197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1197 ↔ endC1 t B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1197 (by decide)]
  rfl

private theorem aux1198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1198 ↔ endC2 t A B {0,4,5} {1,3,6} 2 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1198 (by decide)]
  rfl

private theorem aux1199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1199 ↔ endC2 t A B {0,4,5} {1,3,6} 2 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1199 (by decide)]
  rfl

private theorem aux1200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1200 ↔ endC2 t A B {0,4,5} {1,3,6} 2 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1200 (by decide)]
  rfl

private theorem aux1201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1201 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1201 (by decide)]
  rfl

private theorem aux1202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1202 ↔ endC3b t A B {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1202 (by decide)]
  rfl

private theorem aux1203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1203 ↔ ordFull t A {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1203 (by decide)]
  rfl

private theorem aux1204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1204 ↔ ordFull t B {0,4,5} {1,3,6} 2 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1204 (by decide)]
  rfl

private theorem aux1205 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1205 ↔ endFull t B A {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1205 (by decide)]
  rfl

private theorem aux1206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1206 ↔ endC1 t A {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1206 (by decide)]
  rfl

private theorem aux1207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1207 ↔ endC2 t B A {0,4,5} {1,3,6} 2 3 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1207 (by decide)]
  rfl

private theorem aux1208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1208 ↔ endC2 t B A {0,4,5} {1,3,6} 2 3 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1208 (by decide)]
  rfl

private theorem aux1209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1209 ↔ endC2 t B A {0,4,5} {1,3,6} 2 3 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1209 (by decide)]
  rfl

private theorem aux1210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1210 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1210 (by decide)]
  rfl

private theorem aux1211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1211 ↔ endC3b t B A {0,4,5} {1,3,6} 2 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1211 (by decide)]
  rfl

private theorem aux1212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1212 ↔ ordFull t B {0,4,5} {1,3,6} 2 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1212 (by decide)]
  rfl

private theorem aux1213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1213 ↔ ordFull t A {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1213 (by decide)]
  rfl

private theorem aux1214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1214 ↔ endFull t A B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1214 (by decide)]
  rfl

private theorem aux1215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1215 ↔ endC1 t B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1215 (by decide)]
  rfl

private theorem aux1216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1216 ↔ endC2 t A B {1,3,6} {0,4,5} 2 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1216 (by decide)]
  rfl

private theorem aux1217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1217 ↔ endC2 t A B {1,3,6} {0,4,5} 2 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1217 (by decide)]
  rfl

private theorem aux1218 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1218 ↔ endC2 t A B {1,3,6} {0,4,5} 2 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1218 (by decide)]
  rfl

private theorem aux1219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1219 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1219 (by decide)]
  rfl

private theorem aux1220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1220 ↔ endC3b t A B {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1220 (by decide)]
  rfl

private theorem aux1221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1221 ↔ ordFull t A {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1221 (by decide)]
  rfl

private theorem aux1222 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1222 ↔ ordFull t B {1,3,6} {0,4,5} 2 0 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1222 (by decide)]
  rfl

private theorem aux1223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1223 ↔ endFull t B A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1223 (by decide)]
  rfl

private theorem aux1224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1224 ↔ endC1 t A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1224 (by decide)]
  rfl

private theorem aux1225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1225 ↔ endC2 t B A {1,3,6} {0,4,5} 2 4 1 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1225 (by decide)]
  rfl

private theorem aux1226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1226 ↔ endC2 t B A {1,3,6} {0,4,5} 2 4 3 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1226 (by decide)]
  rfl

private theorem aux1227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1227 ↔ endC2 t B A {1,3,6} {0,4,5} 2 4 6 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1227 (by decide)]
  rfl

private theorem aux1228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1228 ↔ False := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1228 (by decide)]
  rfl

private theorem aux1229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1229 ↔ endC3b t B A {1,3,6} {0,4,5} 2 4 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1229 (by decide)]
  rfl

private theorem aux1230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} :
    v t A B 1230 ↔ ordFull t B {1,3,6} {0,4,5} 2 5 := by
  unfold v Attach35617.val Selector.valuation
  rw [Membership.selector 1230 (by decide)]
  rfl

private theorem c31 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : ¬ v t A B 5 → ¬ v t A B 31 → ¬ v t A B 42 → ¬ v t A B 68 → ¬ v t A B 95 → ¬ v t A B 122 → ¬ v t A B 181 → False := by
  have st : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, Census.bit 35617 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.hasBlockRaw 112) (fun p => Joint.decode 112 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [5, 31, 42, 68, 95, 122, 181] (by decide +kernel)
    (Family.exact_block t h.crit h.sep h.cut h.ha h.hb (Joint.decode 112) (by decide) st)

private theorem c62 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : ¬ v t A B 202 → ¬ v t A B 213 → ¬ v t A B 239 → ¬ v t A B 250 → ¬ v t A B 326 → ¬ v t A B 343 → ¬ v t A B 362 → False := by
  have st : ∀ i ∈ Joint.decode 104, ∀ j ∈ Joint.decode 104, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 104, ∀ j ∈ Joint.decode 104, Census.bit 35617 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.hasBlockRaw 104) (fun p => Joint.decode 104 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [202, 213, 239, 250, 326, 343, 362] (by decide +kernel)
    (Family.exact_block t h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb (Joint.decode 104) (by decide) st)

private theorem c63 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : ¬ v t A B 192 → ¬ v t A B 218 → ¬ v t A B 229 → ¬ v t A B 255 → ¬ v t A B 282 → ¬ v t A B 309 → ¬ v t A B 368 → False := by
  have st : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, ¬ G.graph.Adj (t i) (t j) := by
    intro i hi j hj e
    exact (by decide +kernel : ∀ i ∈ Joint.decode 112, ∀ j ∈ Joint.decode 112, Census.bit 35617 i j ≠ true) i hi j hj ((h.agree i j).mpr e)
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.hasBlockRaw 112) (fun p => Joint.decode 112 ∈ p)
    (fun _ _ ok hp => RawIndex.hasBlockRaw_sound ok hp) [192, 218, 229, 255, 282, 309, 368] (by decide +kernel)
    (Family.exact_block t h.crit h.flip.sep h.flip.cut h.flip.ha h.flip.hb (Joint.decode 112) (by decide) st)

private theorem c44133 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 2 → ¬ v t A B 23 → ¬ v t A B 3 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 22 23 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 2 → ¬ v t A B 23 → ¬ v t A B 1 → ¬ v t A B 871 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 22 23 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨3,1,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux871.mpr h3)

private theorem c44135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.paint ⟨3,1,4,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 118 119 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 114 115 [0, 1, 2, 1, 3, 0, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 9 10 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 117 118 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨3,1,4,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 7 8 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨3,1,4,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux871.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 872 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.armFace ⟨3,1,4,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux872.mp p).1)

private theorem c44146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 873 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 20 21 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,1,4,6⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux873.mp p).1)

private theorem c44148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 871 → ¬ v t A B 872 → ¬ v t A B 873 → ¬ v t A B 188 → False := by
  intro p n0 n1 nb
  rcases (aux871.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux873.mpr hp)
  · exact n0 (aux872.mpr hq)

private theorem c44149 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 2 → ¬ v t A B 3 → ¬ v t A B 11 → ¬ v t A B 874 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face ⟨4,6,3,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux874.mpr h3)

private theorem c44150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 22 23 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.paint ⟨4,6,3,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 170 171 [0, 1, 2, 3, 4, 2, 4] (TradeIndex.paint ⟨4,6,3,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 34 35 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 2 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 1 2 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.paint ⟨4,6,3,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 118 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 117 118 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 8 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 7 8 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux874.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44159 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 875 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 20 21 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,6,3,1⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux875.mp p).1)

private theorem c44161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 876 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 12 13 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.armFace ⟨4,6,3,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux876.mp p).1)

private theorem c44163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 874 → ¬ v t A B 875 → ¬ v t A B 876 → ¬ v t A B 198 → False := by
  intro p n0 n1 nb
  rcases (aux874.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux875.mpr hp)
  · exact n1 (aux876.mpr hq)

private theorem c44164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 189 → ¬ v t A B 210 → ¬ v t A B 190 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,4,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 1 189 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨1,3,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 22 210 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨1,3,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 2 190 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 189 → ¬ v t A B 210 → ¬ v t A B 188 → ¬ v t A B 877 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 1 189 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 22 210 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.face ⟨3,1,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux877.mpr h3)

private theorem c44166 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 190 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 2 190 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.paint ⟨3,1,4,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44167 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 306 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 118 306 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 302 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 114 302 [0, 1, 2, 1, 3, 0, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44169 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 9 197 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨3,1,4,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44170 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 189 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 1 189 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.paint ⟨3,1,4,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44171 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 305 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 117 305 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨3,1,4,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 301 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 113 301 [0, 1, 2, 1, 3, 0, 3] (TradeIndex.paint ⟨3,1,4,6⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c44173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 195 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 7 195 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨3,1,4,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux877.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 878 → ¬ v t A B 209 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 21 209 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.armFace ⟨3,1,4,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux878.mp p).1)

private theorem c44177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 879 → ¬ v t A B 208 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 20 208 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,1,4,6⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux879.mp p).1)

private theorem c44179 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 877 → ¬ v t A B 878 → ¬ v t A B 879 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux877.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux879.mpr hp)
  · exact n0 (aux878.mpr hq)

private theorem c44180 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 189 → ¬ v t A B 190 → ¬ v t A B 198 → ¬ v t A B 880 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 1 189 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 2 190 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.face ⟨4,6,3,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux880.mpr h3)

private theorem c44181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 22 210 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.paint ⟨4,6,3,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 358 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 170 358 [0, 1, 2, 3, 4, 2, 4] (TradeIndex.paint ⟨4,6,3,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 353 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 165 353 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,3,1⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44184 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 34 222 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 189 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 1 189 [0, 1, 0, 1, 2, 0, 2] (TradeIndex.paint ⟨4,6,3,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44186 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 305 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 117 305 [0, 1, 2, 1, 3, 2, 3] (TradeIndex.paint ⟨4,6,3,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44188 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 195 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 7 195 [0, 1, 0, 1, 2, 3, 2] (TradeIndex.paint ⟨4,6,3,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux880.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44190 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 881 → ¬ v t A B 208 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 20 208 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,6,3,1⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux881.mp p).1)

private theorem c44191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 881 → ¬ v t A B 11 → ¬ v t A B 12 → ¬ v t A B 13 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 37 18) (fun q => TradeIndex.armTest ⟨4,6,3,1⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [11, 12, 13] (by decide +kernel) (aux881.mp p).2

private theorem c44192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 882 → ¬ v t A B 200 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 12 200 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.armFace ⟨4,6,3,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux882.mp p).1)

private theorem c44194 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 880 → ¬ v t A B 881 → ¬ v t A B 882 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux880.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux881.mpr hp)
  · exact n1 (aux882.mpr hq)

private theorem c44195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 4 → ¬ v t A B 120 → ¬ v t A B 7 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 119 120 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44196 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 4 → ¬ v t A B 120 → ¬ v t A B 1 → ¬ v t A B 883 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 119 120 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux883.mpr h3)

private theorem c44197 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,4,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44198 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,4,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,4,5⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 10 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 9 10 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,4,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨2,0,4,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44202 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 29 30 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,4,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44203 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 29 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 28 29 [0, 1, 0, 2, 3, 3, 1] (TradeIndex.paint ⟨2,0,4,5⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c44204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 1, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨2,0,4,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux883.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44206 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 884 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux884.mp p).1)

private theorem c44207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 884 → ¬ v t A B 188 → ¬ v t A B 289 → ¬ v t A B 299 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.armRaw 74 33) (fun q => TradeIndex.armTest ⟨2,0,4,5⟩ 0 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [188, 289, 299] (by decide +kernel) (aux884.mp p).2

private theorem c44208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 885 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 111 112 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux885.mp p).1)

private theorem c44209 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 885 → ¬ v t A B 188 → ¬ v t A B 292 → ¬ v t A B 303 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.armRaw 74 36) (fun q => TradeIndex.armTest ⟨2,0,4,5⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [188, 292, 303] (by decide +kernel) (aux885.mp p).2

private theorem c44210 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 883 → ¬ v t A B 884 → ¬ v t A B 885 → ¬ v t A B 188 → False := by
  intro p n0 n1 nb
  rcases (aux883.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux885.mpr hp)
  · exact n0 (aux884.mpr hq)

private theorem c44211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 4 → ¬ v t A B 7 → ¬ v t A B 102 → ¬ v t A B 886 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux886.mpr h3)

private theorem c44212 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 119 120 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨4,5,2,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44213 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 180 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 179 180 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨4,5,2,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 177 178 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,2,0⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 122 123 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨4,5,2,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44216 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 4 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 3 4 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,2,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44217 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 30 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 29 30 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,2,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 6 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 5 6 [0, 1, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨4,5,2,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux886.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 887 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 111 112 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨4,5,2,0⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux887.mp p).1)

private theorem c44223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 888 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 107 108 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨4,5,2,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux888.mp p).1)

private theorem c44225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 886 → ¬ v t A B 887 → ¬ v t A B 888 → ¬ v t A B 289 → False := by
  intro p n0 n1 nb
  rcases (aux886.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux887.mpr hp)
  · exact n1 (aux888.mpr hq)

private theorem c44226 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 191 → ¬ v t A B 307 → ¬ v t A B 194 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,4,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 3 191 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 119 307 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨0,2,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 6 194 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44227 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 191 → ¬ v t A B 307 → ¬ v t A B 188 → ¬ v t A B 889 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 3 191 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 119 307 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux889.mpr h3)

private theorem c44228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 194 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 6 194 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.paint ⟨2,0,4,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 221 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 33 221 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨2,0,4,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 32 220 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,4,5⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 197 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 9 197 [0, 1, 0, 1, 2, 3, 4] (TradeIndex.paint ⟨2,0,4,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 29 217 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨2,0,4,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 193 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 5 193 [0, 1, 0, 1, 2, 2, 3] (TradeIndex.paint ⟨2,0,4,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux889.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 890 → ¬ v t A B 303 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 115 303 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux890.mp p).1)

private theorem c44239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 891 → ¬ v t A B 299 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 111 299 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,0,4,5⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux891.mp p).1)

private theorem c44241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 889 → ¬ v t A B 890 → ¬ v t A B 891 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux889.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux891.mpr hp)
  · exact n0 (aux890.mpr hq)

private theorem c44242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 191 → ¬ v t A B 194 → ¬ v t A B 289 → ¬ v t A B 892 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 3 191 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 6 194 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux892.mpr h3)

private theorem c44243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 307 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 119 307 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.paint ⟨4,5,2,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 367 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 179 367 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨4,5,2,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44245 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 365 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 177 365 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,2,0⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 310 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 122 310 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨4,5,2,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 191 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 3 191 [0, 1, 0, 1, 2, 2, 1] (TradeIndex.paint ⟨4,5,2,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 217 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 29 217 [0, 1, 0, 2, 3, 3, 2] (TradeIndex.paint ⟨4,5,2,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux892.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44252 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 893 → ¬ v t A B 299 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 111 299 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨4,5,2,0⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux893.mp p).1)

private theorem c44254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 894 → ¬ v t A B 295 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 107 295 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.armFace ⟨4,5,2,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux894.mp p).1)

private theorem c44256 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 892 → ¬ v t A B 893 → ¬ v t A B 894 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux892.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux893.mpr hp)
  · exact n1 (aux894.mpr hq)

private theorem c44257 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 5 → ¬ v t A B 122 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 121 122 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 4 5 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 5 → ¬ v t A B 31 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 30 31 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 4 5 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 192 → ¬ v t A B 309 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 121 309 [0, 1, 2, 1, 3, 3, 3] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 4 192 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 192 → ¬ v t A B 218 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 30 218 [0, 1, 0, 2, 3, 3, 3] (TradeIndex.face ⟨1,3,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,3,0,2⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 4 192 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨1,3,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44264 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 192 → ¬ v t A B 368 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 180 368 [0, 1, 2, 3, 4, 4, 4] (TradeIndex.face ⟨0,2,1,3⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,2,1,3⟩) h.flip (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) true 4 192 [0, 1, 0, 1, 2, 2, 2] (TradeIndex.face ⟨0,2,1,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44265 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 12 → ¬ v t A B 22 → ¬ v t A B 13 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,3,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 11 12 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 12 13 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 12 → ¬ v t A B 22 → ¬ v t A B 11 → ¬ v t A B 895 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 11 12 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux895.mpr h3)

private theorem c44267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 13 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 12 13 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.paint ⟨4,1,3,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 153 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 152 153 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44269 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 148 149 [0, 1, 2, 3, 1, 0, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44270 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 19 20 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 12 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 11 12 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.paint ⟨4,1,3,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 151 152 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44274 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux895.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 896 → ¬ v t A B 23 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 22 23 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.armFace ⟨4,1,3,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux896.mp p).1)

private theorem c44278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 897 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 20 21 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,1,3,6⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux897.mp p).1)

private theorem c44280 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 895 → ¬ v t A B 896 → ¬ v t A B 897 → ¬ v t A B 198 → False := by
  intro p n0 n1 nb
  rcases (aux895.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux897.mpr hp)
  · exact n0 (aux896.mpr hq)

private theorem c44281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 12 → ¬ v t A B 13 → ¬ v t A B 1 → ¬ v t A B 898 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 11 12 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 12 13 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face ⟨3,6,4,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux898.mpr h3)

private theorem c44282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 22 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 21 22 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.paint ⟨3,6,4,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 169 170 [0, 1, 2, 3, 4, 2, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44285 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 34 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 33 34 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 152 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 151 152 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 18 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 17 18 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux898.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44291 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 899 → ¬ v t A B 21 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 20 21 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,6,4,1⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux899.mp p).1)

private theorem c44293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 900 → ¬ v t A B 3 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 2 3 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.armFace ⟨3,6,4,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux900.mp p).1)

private theorem c44295 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 898 → ¬ v t A B 899 → ¬ v t A B 900 → ¬ v t A B 188 → False := by
  intro p n0 n1 nb
  rcases (aux898.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux899.mpr hp)
  · exact n1 (aux900.mpr hq)

private theorem c44296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 199 → ¬ v t A B 209 → ¬ v t A B 200 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,3,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 11 199 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 21 209 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨1,4,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 12 200 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44297 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 199 → ¬ v t A B 209 → ¬ v t A B 198 → ¬ v t A B 901 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 11 199 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 21 209 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.face ⟨4,1,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux901.mpr h3)

private theorem c44298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 200 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 12 200 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.paint ⟨4,1,3,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44299 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 340 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 152 340 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44300 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 336 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 148 336 [0, 1, 2, 3, 1, 0, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 207 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 19 207 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨4,1,3,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44302 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 199 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 11 199 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.paint ⟨4,1,3,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44303 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 339 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 151 339 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨4,1,3,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44304 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 335 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 147 335 [0, 1, 2, 3, 1, 0, 3] (TradeIndex.paint ⟨4,1,3,6⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c44305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 205 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 17 205 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨4,1,3,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux901.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44307 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 902 → ¬ v t A B 210 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 22 210 [0, 1, 0, 2, 3, 0, 3] (TradeIndex.armFace ⟨4,1,3,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux902.mp p).1)

private theorem c44309 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 903 → ¬ v t A B 208 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 20 208 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,1,3,6⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux903.mp p).1)

private theorem c44310 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 903 → ¬ v t A B 2 → ¬ v t A B 11 → ¬ v t A B 23 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.armRaw 37 80) (fun q => TradeIndex.armTest ⟨4,1,3,6⟩ 4 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [2, 11, 23] (by decide +kernel) (aux903.mp p).2

private theorem c44311 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 901 → ¬ v t A B 902 → ¬ v t A B 903 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux901.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨4,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux903.mpr hp)
  · exact n0 (aux902.mpr hq)

private theorem c44312 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 199 → ¬ v t A B 200 → ¬ v t A B 188 → ¬ v t A B 904 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 11 199 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 12 200 [0, 1, 0, 2, 1, 0, 3] (TradeIndex.face ⟨3,6,4,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux904.mpr h3)

private theorem c44313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 209 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 21 209 [0, 1, 0, 2, 3, 0, 2] (TradeIndex.paint ⟨3,6,4,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44314 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 357 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 169 357 [0, 1, 2, 3, 4, 2, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 352 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 164 352 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44316 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 221 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 33 221 [0, 1, 0, 2, 3, 4, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 199 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 11 199 [0, 1, 0, 2, 1, 0, 2] (TradeIndex.paint ⟨3,6,4,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 339 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 151 339 [0, 1, 2, 3, 1, 2, 3] (TradeIndex.paint ⟨3,6,4,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44320 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 205 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 17 205 [0, 1, 0, 2, 1, 3, 2] (TradeIndex.paint ⟨3,6,4,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux904.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 905 → ¬ v t A B 208 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 20 208 [0, 1, 0, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,6,4,1⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux905.mp p).1)

private theorem c44324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 906 → ¬ v t A B 190 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 2 190 [0, 1, 0, 1, 2, 0, 3] (TradeIndex.armFace ⟨3,6,4,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux906.mp p).1)

private theorem c44326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 904 → ¬ v t A B 905 → ¬ v t A B 906 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux904.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨3,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux905.mpr hp)
  · exact n1 (aux906.mpr hq)

private theorem c44327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 14 → ¬ v t A B 154 → ¬ v t A B 17 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨0,2,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 153 154 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.face ⟨0,2,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 16 17 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 14 → ¬ v t A B 154 → ¬ v t A B 11 → ¬ v t A B 907 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 153 154 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux907.mpr h3)

private theorem c44329 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 16 17 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.paint ⟨2,0,3,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 35 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 34 35 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨2,0,3,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44331 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 33 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 32 33 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,3,5⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44332 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 20 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 19 20 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨2,0,3,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 14 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.paint ⟨2,0,3,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 26 27 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨2,0,3,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 25 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 24 25 [0, 1, 0, 2, 3, 2, 1] (TradeIndex.paint ⟨2,0,3,5⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨2,0,3,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux907.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44338 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 908 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 149 150 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.armFace ⟨2,0,3,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux908.mp p).1)

private theorem c44340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 909 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 145 146 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨2,0,3,5⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux909.mp p).1)

private theorem c44342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 907 → ¬ v t A B 908 → ¬ v t A B 909 → ¬ v t A B 198 → False := by
  intro p n0 n1 nb
  rcases (aux907.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux909.mpr hp)
  · exact n0 (aux908.mpr hq)

private theorem c44343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 14 → ¬ v t A B 17 → ¬ v t A B 75 → ¬ v t A B 910 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 13 14 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 16 17 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux910.mpr h3)

private theorem c44344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 153 154 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.paint ⟨3,5,2,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 176 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 175 176 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨3,5,2,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44346 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 172 173 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨3,5,2,0⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44347 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 156 157 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨3,5,2,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 27 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 26 27 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,2,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44350 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 25 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 24 25 [0, 1, 0, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,2,0⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 910 → ¬ v t A B 16 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 15 16 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨3,5,2,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux910.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44358 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 201 → ¬ v t A B 341 → ¬ v t A B 204 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,2,3,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 13 201 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨0,2,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 153 341 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.face ⟨0,2,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 16 204 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,2,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44359 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 201 → ¬ v t A B 341 → ¬ v t A B 198 → ¬ v t A B 913 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 13 201 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 153 341 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux913.mpr h3)

private theorem c44360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 16 204 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.paint ⟨2,0,3,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44361 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 222 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 34 222 [0, 1, 0, 2, 3, 4, 3] (TradeIndex.paint ⟨2,0,3,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 220 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 32 220 [0, 1, 0, 2, 3, 4, 1] (TradeIndex.paint ⟨2,0,3,5⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 207 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 19 207 [0, 1, 0, 2, 1, 3, 4] (TradeIndex.paint ⟨2,0,3,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 201 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 13 201 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.paint ⟨2,0,3,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 26 214 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨2,0,3,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 212 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 24 212 [0, 1, 0, 2, 3, 2, 1] (TradeIndex.paint ⟨2,0,3,5⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44367 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 15 203 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨2,0,3,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux913.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 914 → ¬ v t A B 337 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 149 337 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.armFace ⟨2,0,3,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux914.mp p).1)

private theorem c44371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 915 → ¬ v t A B 333 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 145 333 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨2,0,3,5⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux915.mp p).1)

private theorem c44373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 913 → ¬ v t A B 914 → ¬ v t A B 915 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux913.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux915.mpr hp)
  · exact n0 (aux914.mpr hq)

private theorem c44374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 201 → ¬ v t A B 204 → ¬ v t A B 262 → ¬ v t A B 916 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,2,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 13 201 [0, 1, 0, 2, 1, 2, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 16 204 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux916.mpr h3)

private theorem c44375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 341 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 153 341 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.paint ⟨3,5,2,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44376 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 363 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 175 363 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨3,5,2,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 360 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 172 360 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨3,5,2,0⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44378 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 344 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 156 344 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨3,5,2,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 214 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 26 214 [0, 1, 0, 2, 3, 2, 3] (TradeIndex.paint ⟨3,5,2,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44382 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 203 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 15 203 [0, 1, 0, 2, 1, 2, 3] (TradeIndex.paint ⟨3,5,2,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux916.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44384 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 917 → ¬ v t A B 333 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 145 333 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨3,5,2,0⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux917.mp p).1)

private theorem c44386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 918 → ¬ v t A B 268 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 80 268 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.armFace ⟨3,5,2,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux918.mp p).1)

private theorem c44388 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 916 → ¬ v t A B 917 → ¬ v t A B 918 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux916.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,5,2,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux917.mpr hp)
  · exact n1 (aux918.mpr hq)

private theorem c44389 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 15 → ¬ v t A B 156 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 155 156 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 15 → ¬ v t A B 26 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 25 26 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 15 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 174 175 [0, 1, 2, 3, 4, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,2,1,4⟩) h (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) false 14 15 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44393 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 202 → ¬ v t A B 343 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 155 343 [0, 1, 2, 3, 1, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 14 202 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44394 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 202 → ¬ v t A B 213 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 25 213 [0, 1, 0, 2, 3, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,2⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 14 202 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨1,4,0,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44396 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 202 → ¬ v t A B 362 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 174 362 [0, 1, 2, 3, 4, 3, 3] (TradeIndex.face ⟨0,2,1,4⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,2,1,4⟩) h.flip (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) true 14 202 [0, 1, 0, 2, 1, 2, 2] (TradeIndex.face ⟨0,2,1,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44397 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 39 → ¬ v t A B 87 → ¬ v t A B 40 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 38 39 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 39 40 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44398 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 39 → ¬ v t A B 87 → ¬ v t A B 38 → ¬ v t A B 919 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 38 39 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨2,1,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux919.mpr h3)

private theorem c44399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 39 40 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨2,1,4,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux919.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44400 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 64 65 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨2,1,4,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux919.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44401 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 60 61 [0, 1, 1, 2, 3, 0, 4] (TradeIndex.paint ⟨2,1,4,6⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux919.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44402 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 46 47 [0, 1, 1, 0, 2, 3, 4] (TradeIndex.paint ⟨2,1,4,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux919.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44403 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 38 39 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.paint ⟨2,1,4,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux919.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44404 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 63 64 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨2,1,4,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux919.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 920 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨2,1,4,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux920.mp p).1)

private theorem c44410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 921 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 84 85 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨2,1,4,6⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux921.mp p).1)

private theorem c44412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 919 → ¬ v t A B 920 → ¬ v t A B 921 → ¬ v t A B 225 → False := by
  intro p n0 n1 nb
  rcases (aux919.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux921.mpr hp)
  · exact n0 (aux920.mpr hq)

private theorem c44413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 39 → ¬ v t A B 40 → ¬ v t A B 75 → ¬ v t A B 922 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 38 39 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 39 40 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,2,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux922.mpr h3)

private theorem c44414 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.paint ⟨4,6,2,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux922.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 166 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 165 166 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,2,1⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux922.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 98 99 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux922.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 39 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 38 39 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.paint ⟨4,6,2,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux922.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 64 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 63 64 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux922.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 923 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 84 85 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨4,6,2,1⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux923.mp p).1)

private theorem c44425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 924 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.armFace ⟨4,6,2,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux924.mp p).1)

private theorem c44427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 922 → ¬ v t A B 923 → ¬ v t A B 924 → ¬ v t A B 262 → False := by
  intro p n0 n1 nb
  rcases (aux922.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux923.mpr hp)
  · exact n1 (aux924.mpr hq)

private theorem c44428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 226 → ¬ v t A B 274 → ¬ v t A B 227 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,4,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 38 226 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨1,2,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 86 274 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨1,2,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 39 227 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,4,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44429 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 226 → ¬ v t A B 274 → ¬ v t A B 225 → ¬ v t A B 925 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,4,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 38 226 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 86 274 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.face ⟨2,1,4,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux925.mpr h3)

private theorem c44430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 227 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 39 227 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.paint ⟨2,1,4,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 252 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 64 252 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨2,1,4,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44432 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 248 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 60 248 [0, 1, 1, 2, 3, 0, 4] (TradeIndex.paint ⟨2,1,4,6⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44433 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 234 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 46 234 [0, 1, 1, 0, 2, 3, 4] (TradeIndex.paint ⟨2,1,4,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 226 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 38 226 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.paint ⟨2,1,4,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 251 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 63 251 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨2,1,4,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44436 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 247 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 59 247 [0, 1, 1, 2, 3, 0, 3] (TradeIndex.paint ⟨2,1,4,6⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c44437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 232 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 44 232 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨2,1,4,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux925.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 926 → ¬ v t A B 273 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 85 273 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.armFace ⟨2,1,4,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux926.mp p).1)

private theorem c44441 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 927 → ¬ v t A B 272 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 84 272 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨2,1,4,6⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux927.mp p).1)

private theorem c44443 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 925 → ¬ v t A B 926 → ¬ v t A B 927 → ¬ v t A B 38 → False := by
  intro p n0 n1 nb
  rcases (aux925.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,1,4,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux927.mpr hp)
  · exact n0 (aux926.mpr hq)

private theorem c44444 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 226 → ¬ v t A B 227 → ¬ v t A B 262 → ¬ v t A B 928 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,6,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 38 226 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 39 227 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.face ⟨4,6,2,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux928.mpr h3)

private theorem c44445 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 274 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 86 274 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.paint ⟨4,6,2,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 363 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 175 363 [0, 1, 2, 3, 4, 3, 4] (TradeIndex.paint ⟨4,6,2,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44447 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 353 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 165 353 [0, 1, 2, 3, 4, 0, 4] (TradeIndex.paint ⟨4,6,2,1⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44448 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 286 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 98 286 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨4,6,2,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 226 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 38 226 [0, 1, 1, 0, 2, 0, 2] (TradeIndex.paint ⟨4,6,2,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44450 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 251 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 63 251 [0, 1, 1, 2, 3, 2, 3] (TradeIndex.paint ⟨4,6,2,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44452 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 232 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 44 232 [0, 1, 1, 0, 2, 3, 2] (TradeIndex.paint ⟨4,6,2,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux928.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 929 → ¬ v t A B 272 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 84 272 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨4,6,2,1⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux929.mp p).1)

private theorem c44456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 930 → ¬ v t A B 264 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 76 264 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.armFace ⟨4,6,2,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux930.mp p).1)

private theorem c44458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 928 → ¬ v t A B 929 → ¬ v t A B 930 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux928.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux929.mpr hp)
  · exact n1 (aux930.mpr hq)

private theorem c44459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 41 → ¬ v t A B 66 → ¬ v t A B 44 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 65 66 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 41 → ¬ v t A B 66 → ¬ v t A B 38 → ¬ v t A B 931 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 65 66 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux931.mpr h3)

private theorem c44461 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux931.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44462 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 97 98 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux931.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 96 97 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux931.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 47 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 46 47 [0, 1, 1, 0, 2, 3, 4] (TradeIndex.paint ⟨3,0,4,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux931.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 93 94 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux931.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44468 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨3,0,4,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux931.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44470 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 932 → ¬ v t A B 62 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 61 62 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux932.mp p).1)

private theorem c44472 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 933 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 57 58 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux933.mp p).1)

private theorem c44474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 931 → ¬ v t A B 932 → ¬ v t A B 933 → ¬ v t A B 225 → False := by
  intro p n0 n1 nb
  rcases (aux931.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux933.mpr hp)
  · exact n0 (aux932.mpr hq)

private theorem c44475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 41 → ¬ v t A B 44 → ¬ v t A B 48 → ¬ v t A B 934 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 40 41 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux934.mpr h3)

private theorem c44476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 65 66 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux934.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 178 179 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux934.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 178 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 177 178 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux934.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44479 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 68 69 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux934.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 94 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 93 94 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux934.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 43 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 42 43 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux934.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 935 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 57 58 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux935.mp p).1)

private theorem c44487 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 936 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 53 54 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux936.mp p).1)

private theorem c44489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 934 → ¬ v t A B 935 → ¬ v t A B 936 → ¬ v t A B 235 → False := by
  intro p n0 n1 nb
  rcases (aux934.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux935.mpr hp)
  · exact n1 (aux936.mpr hq)

private theorem c44490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 228 → ¬ v t A B 253 → ¬ v t A B 231 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,4,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 40 228 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 65 253 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨0,3,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 43 231 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,4,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44491 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 228 → ¬ v t A B 253 → ¬ v t A B 225 → ¬ v t A B 937 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,4,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 40 228 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 65 253 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux937.mpr h3)

private theorem c44492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 231 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 43 231 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 285 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 97 285 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44494 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 284 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 96 284 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 234 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 46 234 [0, 1, 1, 0, 2, 3, 4] (TradeIndex.paint ⟨3,0,4,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 228 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 40 228 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨3,0,4,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 281 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 93 281 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨3,0,4,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44498 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 280 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 92 280 [0, 1, 2, 0, 3, 3, 1] (TradeIndex.paint ⟨3,0,4,5⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux937.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c44501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 938 → ¬ v t A B 249 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 61 249 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux938.mp p).1)

private theorem c44503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 939 → ¬ v t A B 245 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 57 245 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,0,4,5⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux939.mp p).1)

private theorem c44505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 937 → ¬ v t A B 938 → ¬ v t A B 939 → ¬ v t A B 38 → False := by
  intro p n0 n1 nb
  rcases (aux937.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,0,4,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux939.mpr hp)
  · exact n0 (aux938.mpr hq)

private theorem c44506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 228 → ¬ v t A B 231 → ¬ v t A B 235 → ¬ v t A B 940 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 40 228 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 43 231 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux940.mpr h3)

private theorem c44507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 253 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 65 253 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44508 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 366 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 178 366 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 365 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 177 365 [0, 1, 2, 3, 4, 4, 1] (TradeIndex.paint ⟨4,5,3,0⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 256 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 68 256 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 228 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 40 228 [0, 1, 1, 0, 2, 2, 1] (TradeIndex.paint ⟨4,5,3,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 281 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 93 281 [0, 1, 2, 0, 3, 3, 2] (TradeIndex.paint ⟨4,5,3,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 230 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 42 230 [0, 1, 1, 0, 2, 2, 3] (TradeIndex.paint ⟨4,5,3,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux940.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 941 → ¬ v t A B 245 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 57 245 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux941.mp p).1)

private theorem c44518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 942 → ¬ v t A B 241 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 53 241 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.armFace ⟨4,5,3,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux942.mp p).1)

private theorem c44520 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 940 → ¬ v t A B 941 → ¬ v t A B 942 → ¬ v t A B 48 → False := by
  intro p n0 n1 nb
  rcases (aux940.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux941.mpr hp)
  · exact n1 (aux942.mpr hq)

private theorem c44521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 42 → ¬ v t A B 68 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 67 68 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 42 → ¬ v t A B 95 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 94 95 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 42 → ¬ v t A B 181 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 180 181 [0, 1, 2, 3, 4, 4, 4] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,3,1,2⟩) h (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) false 41 42 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 229 → ¬ v t A B 255 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 67 255 [0, 1, 1, 2, 3, 3, 3] (TradeIndex.face ⟨0,3,1,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,2⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 41 229 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨0,3,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44526 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 229 → ¬ v t A B 282 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 94 282 [0, 1, 2, 0, 3, 3, 3] (TradeIndex.face ⟨1,2,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 41 229 [0, 1, 1, 0, 2, 2, 2] (TradeIndex.face ⟨1,2,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 49 → ¬ v t A B 131 → ¬ v t A B 50 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 130 131 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 49 50 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 49 → ¬ v t A B 131 → ¬ v t A B 48 → ¬ v t A B 943 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 130 131 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨2,1,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux943.mpr h3)

private theorem c44531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 49 50 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 69 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 68 69 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 61 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 60 61 [0, 1, 1, 2, 3, 0, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44534 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 56 57 [0, 1, 1, 2, 0, 3, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44535 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 66 67 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44538 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 54 55 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux943.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 944 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 129 130 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.armFace ⟨2,1,3,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux944.mp p).1)

private theorem c44542 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 945 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 128 129 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨2,1,3,6⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux945.mp p).1)

private theorem c44544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 943 → ¬ v t A B 944 → ¬ v t A B 945 → ¬ v t A B 235 → False := by
  intro p n0 n1 nb
  rcases (aux943.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux945.mpr hp)
  · exact n0 (aux944.mpr hq)

private theorem c44545 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 49 → ¬ v t A B 50 → ¬ v t A B 102 → ¬ v t A B 946 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 49 50 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,2,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux946.mpr h3)

private theorem c44546 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 130 131 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.paint ⟨3,6,2,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux946.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44547 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 180 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 179 180 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux946.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 142 143 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux946.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 49 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 48 49 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.paint ⟨3,6,2,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux946.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44551 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 67 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 66 67 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux946.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44553 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 55 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 54 55 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux946.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44555 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 947 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 128 129 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨3,6,2,1⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux947.mp p).1)

private theorem c44557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 948 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 103 104 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.armFace ⟨3,6,2,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux948.mp p).1)

private theorem c44559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 946 → ¬ v t A B 947 → ¬ v t A B 948 → ¬ v t A B 289 → False := by
  intro p n0 n1 nb
  rcases (aux946.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux947.mpr hp)
  · exact n1 (aux948.mpr hq)

private theorem c44560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 236 → ¬ v t A B 318 → ¬ v t A B 237 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,2,3,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 48 236 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨1,2,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 130 318 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨1,2,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 49 237 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,2,3,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 236 → ¬ v t A B 318 → ¬ v t A B 235 → ¬ v t A B 949 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,1,3,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 48 236 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 130 318 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.face ⟨2,1,3,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux949.mpr h3)

private theorem c44562 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 237 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 49 237 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 256 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 68 256 [0, 1, 1, 2, 3, 3, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44564 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 248 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 60 248 [0, 1, 1, 2, 3, 0, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 244 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 56 244 [0, 1, 1, 2, 0, 3, 4] (TradeIndex.paint ⟨2,1,3,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44566 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 236 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 48 236 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.paint ⟨2,1,3,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44567 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 254 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 66 254 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 246 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 58 246 [0, 1, 1, 2, 3, 0, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 242 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 54 242 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨2,1,3,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux949.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 950 → ¬ v t A B 317 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 129 317 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.armFace ⟨2,1,3,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux950.mp p).1)

private theorem c44573 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 951 → ¬ v t A B 316 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 128 316 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨2,1,3,6⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux951.mp p).1)

private theorem c44575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 949 → ¬ v t A B 950 → ¬ v t A B 951 → ¬ v t A B 48 → False := by
  intro p n0 n1 nb
  rcases (aux949.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,1,3,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux951.mpr hp)
  · exact n0 (aux950.mpr hq)

private theorem c44576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 236 → ¬ v t A B 237 → ¬ v t A B 289 → ¬ v t A B 952 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,6,2,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 48 236 [0, 1, 1, 2, 0, 0, 2] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 49 237 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.face ⟨3,6,2,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux952.mpr h3)

private theorem c44577 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 318 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 130 318 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.paint ⟨3,6,2,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux952.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 367 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 179 367 [0, 1, 2, 3, 4, 4, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux952.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 352 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 164 352 [0, 1, 2, 3, 4, 0, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux952.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 330 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 142 330 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨3,6,2,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux952.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 254 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 66 254 [0, 1, 1, 2, 3, 3, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux952.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44584 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 242 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 54 242 [0, 1, 1, 2, 0, 3, 2] (TradeIndex.paint ⟨3,6,2,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux952.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 953 → ¬ v t A B 316 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 128 316 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨3,6,2,1⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux953.mp p).1)

private theorem c44588 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 954 → ¬ v t A B 291 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 103 291 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.armFace ⟨3,6,2,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux954.mp p).1)

private theorem c44590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 952 → ¬ v t A B 953 → ¬ v t A B 954 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux952.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,6,2,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux953.mpr hp)
  · exact n1 (aux954.mpr hq)

private theorem c44591 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 51 → ¬ v t A B 62 → ¬ v t A B 54 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 50 51 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 61 62 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 53 54 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44592 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 51 → ¬ v t A B 62 → ¬ v t A B 48 → ¬ v t A B 955 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 50 51 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 61 62 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux955.mpr h3)

private theorem c44593 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 54 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 53 54 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux955.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44594 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 141 142 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux955.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 140 141 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux955.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 57 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 56 57 [0, 1, 1, 2, 0, 3, 4] (TradeIndex.paint ⟨4,0,3,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux955.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 51 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 50 51 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux955.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44598 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 137 138 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux955.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44602 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 956 → ¬ v t A B 66 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 65 66 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.armFace ⟨4,0,3,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux956.mp p).1)

private theorem c44604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 957 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 57 58 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,0,3,5⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux957.mp p).1)

private theorem c44606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 955 → ¬ v t A B 956 → ¬ v t A B 957 → ¬ v t A B 235 → False := by
  intro p n0 n1 nb
  rcases (aux955.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux957.mpr hp)
  · exact n0 (aux956.mpr hq)

private theorem c44607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 51 → ¬ v t A B 54 → ¬ v t A B 38 → ¬ v t A B 958 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 50 51 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 53 54 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux958.mpr h3)

private theorem c44609 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 173 174 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux958.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 173 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 172 173 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux958.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 65 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 64 65 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux958.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44613 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 138 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 137 138 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux958.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 53 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 52 53 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux958.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 959 → ¬ v t A B 58 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 57 58 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux959.mp p).1)

private theorem c44619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 960 → ¬ v t A B 44 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 43 44 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux960.mp p).1)

private theorem c44621 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 958 → ¬ v t A B 959 → ¬ v t A B 960 → ¬ v t A B 225 → False := by
  intro p n0 n1 nb
  rcases (aux958.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux959.mpr hp)
  · exact n1 (aux960.mpr hq)

private theorem c44622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 238 → ¬ v t A B 249 → ¬ v t A B 241 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,3,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 50 238 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 61 249 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨0,4,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 53 241 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,3,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 238 → ¬ v t A B 249 → ¬ v t A B 235 → ¬ v t A B 961 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,3,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 50 238 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 61 249 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux961.mpr h3)

private theorem c44624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 241 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 53 241 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 329 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 141 329 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44626 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 328 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 140 328 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,3,5⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 244 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 56 244 [0, 1, 1, 2, 0, 3, 4] (TradeIndex.paint ⟨4,0,3,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44628 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 238 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 50 238 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.paint ⟨4,0,3,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44629 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 325 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 137 325 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨4,0,3,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 240 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 52 240 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨4,0,3,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux961.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44633 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 962 → ¬ v t A B 253 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 65 253 [0, 1, 1, 2, 3, 3, 1] (TradeIndex.armFace ⟨4,0,3,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux962.mp p).1)

private theorem c44635 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 963 → ¬ v t A B 245 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 57 245 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨4,0,3,5⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux963.mp p).1)

private theorem c44637 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 961 → ¬ v t A B 962 → ¬ v t A B 963 → ¬ v t A B 48 → False := by
  intro p n0 n1 nb
  rcases (aux961.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨4,0,3,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux963.mpr hp)
  · exact n0 (aux962.mpr hq)

private theorem c44638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 238 → ¬ v t A B 241 → ¬ v t A B 225 → ¬ v t A B 964 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 50 238 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 53 241 [0, 1, 1, 2, 0, 3, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux964.mpr h3)

private theorem c44639 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 249 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 61 249 [0, 1, 1, 2, 3, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44640 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 361 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 173 361 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44641 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 360 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 172 360 [0, 1, 2, 3, 4, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 {2} 3 (Or.inr rfl)))

private theorem c44642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 252 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 64 252 [0, 1, 1, 2, 3, 2, 4] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 238 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 50 238 [0, 1, 1, 2, 0, 2, 1] (TradeIndex.paint ⟨3,5,4,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 325 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 137 325 [0, 1, 2, 3, 0, 3, 2] (TradeIndex.paint ⟨3,5,4,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44645 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 324 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 136 324 [0, 1, 2, 3, 0, 3, 1] (TradeIndex.paint ⟨3,5,4,0⟩ {2} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 {2} 2 (Or.inl rfl)))

private theorem c44646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 240 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 52 240 [0, 1, 1, 2, 0, 2, 3] (TradeIndex.paint ⟨3,5,4,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux964.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 965 → ¬ v t A B 245 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 57 245 [0, 1, 1, 2, 3, 0, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux965.mp p).1)

private theorem c44650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 966 → ¬ v t A B 231 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 43 231 [0, 1, 1, 0, 2, 3, 1] (TradeIndex.armFace ⟨3,5,4,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux966.mp p).1)

private theorem c44652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 964 → ¬ v t A B 965 → ¬ v t A B 966 → ¬ v t A B 38 → False := by
  intro p n0 n1 nb
  rcases (aux964.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨3,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux965.mpr hp)
  · exact n1 (aux966.mpr hq)

private theorem c44653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 52 → ¬ v t A B 63 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 62 63 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 51 52 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 52 → ¬ v t A B 139 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 138 139 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 51 52 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44656 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 52 → ¬ v t A B 175 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 174 175 [0, 1, 2, 3, 4, 3, 3] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,4,1,2⟩) h (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) false 51 52 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 239 → ¬ v t A B 250 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 62 250 [0, 1, 1, 2, 3, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 51 239 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 239 → ¬ v t A B 326 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 138 326 [0, 1, 2, 3, 0, 3, 3] (TradeIndex.face ⟨1,2,0,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,2,0,4⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 51 239 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨1,2,0,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44660 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 239 → ¬ v t A B 362 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 174 362 [0, 1, 2, 3, 4, 3, 3] (TradeIndex.face ⟨0,4,1,2⟩ 1 3 2 4) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.rainbow (r := ⟨0,4,1,2⟩) h.flip (by decide) (by decide) (by decide) (by decide)
      ((litPat (t := t) (A := A) (B := B) true 51 239 [0, 1, 1, 2, 0, 2, 2] (TradeIndex.face ⟨0,4,1,2⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44661 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 76 → ¬ v t A B 86 → ¬ v t A B 77 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,2,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 76 → ¬ v t A B 86 → ¬ v t A B 75 → ¬ v t A B 967 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux967.mpr h3)

private theorem c44663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 77 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.paint ⟨4,1,2,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 157 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 156 157 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 149 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 148 149 [0, 1, 2, 3, 1, 0, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 83 84 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.paint ⟨4,1,2,6⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44668 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 154 155 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 81 82 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux967.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 968 → ¬ v t A B 87 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 86 87 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.armFace ⟨4,1,2,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux968.mp p).1)

private theorem c44674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 969 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 84 85 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨4,1,2,6⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux969.mp p).1)

private theorem c44676 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 967 → ¬ v t A B 968 → ¬ v t A B 969 → ¬ v t A B 262 → False := by
  intro p n0 n1 nb
  rcases (aux967.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux969.mpr hp)
  · exact n0 (aux968.mpr hq)

private theorem c44677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 76 → ¬ v t A B 77 → ¬ v t A B 38 → ¬ v t A B 970 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨2,6,4,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 76 77 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.face ⟨2,6,4,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux970.mpr h3)

private theorem c44678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 86 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 85 86 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44679 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 174 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 173 174 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44680 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 163 164 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 98 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 97 98 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 76 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 75 76 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44683 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 155 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 154 155 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 82 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 81 82 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux970.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44687 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 971 → ¬ v t A B 85 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 84 85 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨2,6,4,1⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux971.mp p).1)

private theorem c44689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 972 → ¬ v t A B 40 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 39 40 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.armFace ⟨2,6,4,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux972.mp p).1)

private theorem c44691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 970 → ¬ v t A B 971 → ¬ v t A B 972 → ¬ v t A B 225 → False := by
  intro p n0 n1 nb
  rcases (aux970.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux971.mpr hp)
  · exact n1 (aux972.mpr hq)

private theorem c44692 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 263 → ¬ v t A B 273 → ¬ v t A B 264 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,4,2,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 75 263 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 85 273 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨1,4,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 76 264 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,4,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 263 → ¬ v t A B 273 → ¬ v t A B 262 → ¬ v t A B 973 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,1,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 75 263 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 85 273 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.face ⟨4,1,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux973.mpr h3)

private theorem c44694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 264 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 76 264 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.paint ⟨4,1,2,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 344 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 156 344 [0, 1, 2, 3, 1, 3, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44696 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 336 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 148 336 [0, 1, 2, 3, 1, 0, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 271 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 83 271 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨4,1,2,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 342 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 154 342 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 334 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 146 334 [0, 1, 2, 3, 1, 0, 2] (TradeIndex.paint ⟨4,1,2,6⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c44701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 269 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 81 269 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨4,1,2,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux973.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44703 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 974 → ¬ v t A B 274 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 86 274 [0, 1, 2, 0, 3, 0, 3] (TradeIndex.armFace ⟨4,1,2,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux974.mp p).1)

private theorem c44705 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 975 → ¬ v t A B 272 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 84 272 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨4,1,2,6⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux975.mp p).1)

private theorem c44707 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 973 → ¬ v t A B 974 → ¬ v t A B 975 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux973.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨4,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux975.mpr hp)
  · exact n0 (aux974.mpr hq)

private theorem c44708 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 263 → ¬ v t A B 264 → ¬ v t A B 225 → ¬ v t A B 976 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,4,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 75 263 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.face ⟨2,6,4,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 76 264 [0, 1, 2, 0, 1, 0, 3] (TradeIndex.face ⟨2,6,4,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 37 225 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux976.mpr h3)

private theorem c44709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 273 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 85 273 [0, 1, 2, 0, 3, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 361 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 173 361 [0, 1, 2, 3, 4, 3, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 351 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 163 351 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 285 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 97 285 [0, 1, 2, 0, 3, 4, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 263 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 75 263 [0, 1, 2, 0, 1, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44714 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 342 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 154 342 [0, 1, 2, 3, 1, 3, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44715 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 334 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 146 334 [0, 1, 2, 3, 1, 0, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {3} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 {3} 2 (Or.inl rfl)))

private theorem c44716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 269 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 81 269 [0, 1, 2, 0, 1, 3, 2] (TradeIndex.paint ⟨2,6,4,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux976.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 977 → ¬ v t A B 272 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 84 272 [0, 1, 2, 0, 3, 0, 1] (TradeIndex.armFace ⟨2,6,4,1⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux977.mp p).1)

private theorem c44720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 978 → ¬ v t A B 227 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 39 227 [0, 1, 1, 0, 2, 0, 3] (TradeIndex.armFace ⟨2,6,4,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux978.mp p).1)

private theorem c44722 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 976 → ¬ v t A B 977 → ¬ v t A B 978 → ¬ v t A B 38 → False := by
  intro p n0 n1 nb
  rcases (aux976.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 37 38 [0, 1, 1, 0, 2, 0, 1] (TradeIndex.face ⟨2,6,4,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux977.mpr hp)
  · exact n1 (aux978.mpr hq)

private theorem c44723 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 78 → ¬ v t A B 150 → ¬ v t A B 81 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 77 78 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨0,3,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 149 150 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.face ⟨0,3,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 78 → ¬ v t A B 150 → ¬ v t A B 75 → ¬ v t A B 979 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 77 78 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 149 150 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux979.mpr h3)

private theorem c44725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 81 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.paint ⟨3,0,2,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux979.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44726 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 99 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 98 99 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux979.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 97 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 96 97 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,2,5⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux979.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 84 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 83 84 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨3,0,2,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux979.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44729 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 77 78 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.paint ⟨3,0,2,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux979.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44730 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 90 91 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨3,0,2,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux979.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44734 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 980 → ¬ v t A B 154 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 153 154 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.armFace ⟨3,0,2,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux980.mp p).1)

private theorem c44736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 981 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 145 146 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨3,0,2,5⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux981.mp p).1)

private theorem c44738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 979 → ¬ v t A B 980 → ¬ v t A B 981 → ¬ v t A B 262 → False := by
  intro p n0 n1 nb
  rcases (aux979.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux981.mpr hp)
  · exact n0 (aux980.mpr hq)

private theorem c44739 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 78 → ¬ v t A B 81 → ¬ v t A B 11 → ¬ v t A B 982 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 77 78 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 80 81 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux982.mpr h3)

private theorem c44740 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 150 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 149 150 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux982.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44741 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 171 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 170 171 [0, 1, 2, 3, 4, 2, 4] (TradeIndex.paint ⟨2,5,3,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux982.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 167 168 [0, 1, 2, 3, 4, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux982.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44744 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 78 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 77 78 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux982.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 91 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 90 91 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨2,5,3,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux982.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 983 → ¬ v t A B 146 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 145 146 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨2,5,3,0⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux983.mp p).1)

private theorem c44751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 984 → ¬ v t A B 17 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 16 17 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.armFace ⟨2,5,3,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux984.mp p).1)

private theorem c44753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 982 → ¬ v t A B 983 → ¬ v t A B 984 → ¬ v t A B 198 → False := by
  intro p n0 n1 nb
  rcases (aux982.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux983.mpr hp)
  · exact n1 (aux984.mpr hq)

private theorem c44754 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 265 → ¬ v t A B 337 → ¬ v t A B 268 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,3,2,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 77 265 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨0,3,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 149 337 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.face ⟨0,3,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 80 268 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,3,2,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 265 → ¬ v t A B 337 → ¬ v t A B 262 → ¬ v t A B 985 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,0,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 77 265 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 149 337 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 74 262 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux985.mpr h3)

private theorem c44756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 268 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 80 268 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.paint ⟨3,0,2,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 286 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 98 286 [0, 1, 2, 0, 3, 4, 3] (TradeIndex.paint ⟨3,0,2,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 284 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 96 284 [0, 1, 2, 0, 3, 4, 1] (TradeIndex.paint ⟨3,0,2,5⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 271 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 83 271 [0, 1, 2, 0, 1, 3, 4] (TradeIndex.paint ⟨3,0,2,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44760 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 265 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 77 265 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.paint ⟨3,0,2,5⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44761 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 278 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 90 278 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨3,0,2,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 276 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 88 276 [0, 1, 2, 0, 3, 2, 1] (TradeIndex.paint ⟨3,0,2,5⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 267 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 79 267 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨3,0,2,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux985.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44765 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 986 → ¬ v t A B 341 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 153 341 [0, 1, 2, 3, 1, 3, 1] (TradeIndex.armFace ⟨3,0,2,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux986.mp p).1)

private theorem c44767 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 987 → ¬ v t A B 333 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 145 333 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨3,0,2,5⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux987.mp p).1)

private theorem c44769 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 985 → ¬ v t A B 986 → ¬ v t A B 987 → ¬ v t A B 75 → False := by
  intro p n0 n1 nb
  rcases (aux985.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 74 75 [0, 1, 2, 0, 1, 0, 1] (TradeIndex.face ⟨3,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux987.mpr hp)
  · exact n0 (aux986.mpr hq)

private theorem c44770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 265 → ¬ v t A B 268 → ¬ v t A B 198 → ¬ v t A B 988 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,3,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 77 265 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 80 268 [0, 1, 2, 0, 1, 3, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 10 198 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux988.mpr h3)

private theorem c44771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 337 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 149 337 [0, 1, 2, 3, 1, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44772 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 358 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 170 358 [0, 1, 2, 3, 4, 2, 4] (TradeIndex.paint ⟨2,5,3,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44773 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 355 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 167 355 [0, 1, 2, 3, 4, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44774 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 340 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 152 340 [0, 1, 2, 3, 1, 2, 4] (TradeIndex.paint ⟨2,5,3,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 265 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 77 265 [0, 1, 2, 0, 1, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44776 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 278 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 90 278 [0, 1, 2, 0, 3, 2, 3] (TradeIndex.paint ⟨2,5,3,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 276 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 88 276 [0, 1, 2, 0, 3, 2, 1] (TradeIndex.paint ⟨2,5,3,0⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 267 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 79 267 [0, 1, 2, 0, 1, 2, 3] (TradeIndex.paint ⟨2,5,3,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux988.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44780 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 989 → ¬ v t A B 333 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 145 333 [0, 1, 2, 3, 1, 0, 1] (TradeIndex.armFace ⟨2,5,3,0⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux989.mp p).1)

private theorem c44782 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 990 → ¬ v t A B 204 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 16 204 [0, 1, 0, 2, 1, 3, 1] (TradeIndex.armFace ⟨2,5,3,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux990.mp p).1)

private theorem c44784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 988 → ¬ v t A B 989 → ¬ v t A B 990 → ¬ v t A B 11 → False := by
  intro p n0 n1 nb
  rcases (aux988.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 10 11 [0, 1, 0, 2, 1, 0, 1] (TradeIndex.face ⟨2,5,3,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux989.mpr hp)
  · exact n1 (aux990.mpr hq)

private theorem c44785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 79 → ¬ v t A B 151 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 150 151 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,4⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 78 79 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44786 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 79 → ¬ v t A B 90 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 89 90 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨1,4,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,3⟩) h (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) false 78 79 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 266 → ¬ v t A B 338 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 150 338 [0, 1, 2, 3, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨0,3,1,4⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 78 266 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨0,3,1,4⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44790 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 266 → ¬ v t A B 277 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 89 277 [0, 1, 2, 0, 3, 2, 2] (TradeIndex.face ⟨1,4,0,3⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr
    (TradeIndex.forced (r := ⟨1,4,0,3⟩) h.flip (by decide) (by decide) ((litPat (t := t) (A := A) (B := B) true 78 266 [0, 1, 2, 0, 1, 2, 2] (TradeIndex.face ⟨1,4,0,3⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p)))

private theorem c44793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 103 → ¬ v t A B 130 → ¬ v t A B 104 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 102 103 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 129 130 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 103 104 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 103 → ¬ v t A B 130 → ¬ v t A B 102 → ¬ v t A B 991 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,6⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 102 103 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 129 130 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux991.mpr h3)

private theorem c44795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 104 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 103 104 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.paint ⟨3,1,2,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux991.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 123 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 122 123 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨3,1,2,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux991.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44797 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 115 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 114 115 [0, 1, 2, 1, 3, 0, 4] (TradeIndex.paint ⟨3,1,2,6⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux991.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 110 111 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨3,1,2,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux991.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 120 121 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux991.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 992 → ¬ v t A B 131 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 130 131 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.armFace ⟨3,1,2,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux992.mp p).1)

private theorem c44806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 993 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 128 129 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨3,1,2,6⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux993.mp p).1)

private theorem c44808 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 991 → ¬ v t A B 992 → ¬ v t A B 993 → ¬ v t A B 289 → False := by
  intro p n0 n1 nb
  rcases (aux991.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux993.mpr hp)
  · exact n0 (aux992.mpr hq)

private theorem c44809 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 103 → ¬ v t A B 104 → ¬ v t A B 48 → ¬ v t A B 994 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,1⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 102 103 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 103 104 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,3,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux994.mpr h3)

private theorem c44810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 130 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 129 130 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 179 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 178 179 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 164 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 163 164 [0, 1, 2, 3, 4, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 142 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 141 142 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 103 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 102 103 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 121 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 120 121 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44817 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 109 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 108 109 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux994.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 995 → ¬ v t A B 129 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 128 129 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨2,6,3,1⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux995.mp p).1)

private theorem c44821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 996 → ¬ v t A B 50 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 49 50 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.armFace ⟨2,6,3,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux996.mp p).1)

private theorem c44823 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 994 → ¬ v t A B 995 → ¬ v t A B 996 → ¬ v t A B 235 → False := by
  intro p n0 n1 nb
  rcases (aux994.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux995.mpr hp)
  · exact n1 (aux996.mpr hq)

private theorem c44824 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 290 → ¬ v t A B 317 → ¬ v t A B 291 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨1,3,2,6⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 102 290 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 129 317 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨1,3,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 103 291 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face (TradeIndex.rev ⟨1,3,2,6⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 290 → ¬ v t A B 317 → ¬ v t A B 289 → ¬ v t A B 997 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨3,1,2,6⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 102 290 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 129 317 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.face ⟨3,1,2,6⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux997.mpr h3)

private theorem c44826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 291 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 103 291 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.paint ⟨3,1,2,6⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44827 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 310 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 122 310 [0, 1, 2, 1, 3, 3, 4] (TradeIndex.paint ⟨3,1,2,6⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44828 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 302 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 114 302 [0, 1, 2, 1, 3, 0, 4] (TradeIndex.paint ⟨3,1,2,6⟩ {4} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 {4} 3 (Or.inr rfl)))

private theorem c44829 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 298 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 110 298 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨3,1,2,6⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 308 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 120 308 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 300 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 112 300 [0, 1, 2, 1, 3, 0, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {4} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 {4} 2 (Or.inl rfl)))

private theorem c44833 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 296 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 108 296 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨3,1,2,6⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux997.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 998 → ¬ v t A B 318 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 130 318 [0, 1, 2, 3, 0, 0, 3] (TradeIndex.armFace ⟨3,1,2,6⟩ 1) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux998.mp p).1)

private theorem c44837 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 999 → ¬ v t A B 316 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 128 316 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨3,1,2,6⟩ 3) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux999.mp p).1)

private theorem c44839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 997 → ¬ v t A B 998 → ¬ v t A B 999 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux997.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨3,1,2,6⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux999.mpr hp)
  · exact n0 (aux998.mpr hq)

private theorem c44840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 290 → ¬ v t A B 291 → ¬ v t A B 235 → ¬ v t A B 1000 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,6,3,1⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 102 290 [0, 1, 2, 1, 0, 0, 2] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 103 291 [0, 1, 2, 1, 0, 0, 3] (TradeIndex.face ⟨2,6,3,1⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 47 235 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux1000.mpr h3)

private theorem c44841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 317 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 129 317 [0, 1, 2, 3, 0, 0, 2] (TradeIndex.paint ⟨2,6,3,1⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1000.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 366 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 178 366 [0, 1, 2, 3, 4, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1000.mp p).1 {0} 3 (Or.inr rfl)))

private theorem c44844 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 329 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 141 329 [0, 1, 2, 3, 0, 4, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {5} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1000.mp p).1 {5} 3 (Or.inr rfl)))

private theorem c44846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 308 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 120 308 [0, 1, 2, 1, 3, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {0} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1000.mp p).1 {0} 2 (Or.inl rfl)))

private theorem c44848 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 296 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 108 296 [0, 1, 2, 1, 0, 3, 2] (TradeIndex.paint ⟨2,6,3,1⟩ {5} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1000.mp p).1 {5} 2 (Or.inl rfl)))

private theorem c44850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1001 → ¬ v t A B 316 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 128 316 [0, 1, 2, 3, 0, 0, 1] (TradeIndex.armFace ⟨2,6,3,1⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1001.mp p).1)

private theorem c44852 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1002 → ¬ v t A B 237 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 49 237 [0, 1, 1, 2, 0, 0, 3] (TradeIndex.armFace ⟨2,6,3,1⟩ 6) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1002.mp p).1)

private theorem c44854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1000 → ¬ v t A B 1001 → ¬ v t A B 1002 → ¬ v t A B 48 → False := by
  intro p n0 n1 nb
  rcases (aux1000.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 47 48 [0, 1, 1, 2, 0, 0, 1] (TradeIndex.face ⟨2,6,3,1⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux1001.mpr hp)
  · exact n1 (aux1002.mpr hq)

private theorem c44855 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 105 → ¬ v t A B 116 → ¬ v t A B 108 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,5⟩) h (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) false 104 105 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 107 108 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 105 → ¬ v t A B 116 → ¬ v t A B 102 → ¬ v t A B 1003 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,5⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 104 105 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux1003.mpr h3)

private theorem c44857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 108 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 107 108 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.paint ⟨4,0,2,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1003.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44858 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 143 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 142 143 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1003.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 141 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 140 141 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,2,5⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1003.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44860 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 111 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 110 111 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨4,0,2,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1003.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44862 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 134 135 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1003.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44864 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 106 107 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1003.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1004 → ¬ v t A B 120 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 119 120 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨4,0,2,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1004.mp p).1)

private theorem c44868 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1005 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 111 112 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨4,0,2,5⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1005.mp p).1)

private theorem c44870 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1003 → ¬ v t A B 1004 → ¬ v t A B 1005 → ¬ v t A B 289 → False := by
  intro p n0 n1 nb
  rcases (aux1003.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux1005.mpr hp)
  · exact n0 (aux1004.mpr hq)

private theorem c44871 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 105 → ¬ v t A B 108 → ¬ v t A B 1 → ¬ v t A B 1006 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,0⟩) h (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) false 104 105 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) false 107 108 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux1006.mpr h3)

private theorem c44872 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 116 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 115 116 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1006.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 170 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 169 170 [0, 1, 2, 3, 4, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1006.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44874 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 168 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 167 168 [0, 1, 2, 3, 4, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1006.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44875 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 119 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 118 119 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1006.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 135 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 134 135 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1006.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 107 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 106 107 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1006.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1007 → ¬ v t A B 112 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 111 112 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1007.mp p).1)

private theorem c44882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1007 → ¬ v t A B 188 → ¬ v t A B 191 → ¬ v t A B 194 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.armRaw 74 5) (fun q => TradeIndex.armTest ⟨2,5,4,0⟩ 2 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [188, 191, 194] (by decide +kernel) (aux1007.mp p).2

private theorem c44883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1008 → ¬ v t A B 7 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) false 6 7 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1008.mp p).1)

private theorem c44884 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1008 → ¬ v t A B 188 → ¬ v t A B 289 → ¬ v t A B 299 → False := by
  intro p
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.armRaw 74 33) (fun q => TradeIndex.armTest ⟨2,5,4,0⟩ 5 q = true)
    (fun _ _ ok ha => RawIndex.armRaw_sound ok (by decide) (by decide) ha)
    [188, 289, 299] (by decide +kernel) (aux1008.mp p).2

private theorem c44885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1006 → ¬ v t A B 1007 → ¬ v t A B 1008 → ¬ v t A B 188 → False := by
  intro p n0 n1 nb
  rcases (aux1006.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux1007.mpr hp)
  · exact n1 (aux1008.mpr hq)

private theorem c44886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 292 → ¬ v t A B 303 → ¬ v t A B 295 → False := by
  intro p n1 n2
  rcases TradeIndex.eitherSplit (r := ⟨0,4,2,5⟩) h.flip (by decide) (by decide)
    ((litPat (t := t) (A := A) (B := B) true 104 292 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 115 303 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨0,4,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 107 295 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face (TradeIndex.rev ⟨0,4,2,5⟩) 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)

private theorem c44887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 292 → ¬ v t A B 303 → ¬ v t A B 289 → ¬ v t A B 1009 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨4,0,2,5⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 104 292 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 115 303 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 101 289 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux1009.mpr h3)

private theorem c44888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 295 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 107 295 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.paint ⟨4,0,2,5⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1009.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 330 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 142 330 [0, 1, 2, 3, 0, 4, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1009.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 328 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 140 328 [0, 1, 2, 3, 0, 4, 1] (TradeIndex.paint ⟨4,0,2,5⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1009.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44891 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 298 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 110 298 [0, 1, 2, 1, 0, 3, 4] (TradeIndex.paint ⟨4,0,2,5⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1009.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44893 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 322 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 134 322 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1009.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44895 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 294 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 106 294 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨4,0,2,5⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1009.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1010 → ¬ v t A B 307 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 119 307 [0, 1, 2, 1, 3, 3, 1] (TradeIndex.armFace ⟨4,0,2,5⟩ 0) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1010.mp p).1)

private theorem c44899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1011 → ¬ v t A B 299 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 111 299 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨4,0,2,5⟩ 4) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1011.mp p).1)

private theorem c44901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1009 → ¬ v t A B 1010 → ¬ v t A B 1011 → ¬ v t A B 102 → False := by
  intro p n0 n1 nb
  rcases (aux1009.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 101 102 [0, 1, 2, 1, 0, 0, 1] (TradeIndex.face ⟨4,0,2,5⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n1 (aux1011.mpr hp)
  · exact n0 (aux1010.mpr hq)

private theorem c44902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 292 → ¬ v t A B 295 → ¬ v t A B 188 → ¬ v t A B 1012 → False := by
  intro p n1 n2 n3
  rcases TradeIndex.trigger (r := ⟨2,5,4,0⟩) h.flip (by decide) (by decide +kernel)
    ((litPat (t := t) (A := A) (B := B) true 104 292 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mp p) with h1 | h2 | h3
  · exact n1 ((litPat (t := t) (A := A) (B := B) true 107 295 [0, 1, 2, 1, 0, 3, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 3 2 2) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h1)
  · exact n2 ((litPat (t := t) (A := A) (B := B) true 0 188 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr h2)
  · exact n3 (aux1012.mpr h3)

private theorem c44903 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 303 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 115 303 [0, 1, 2, 1, 3, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ ∅ 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 ∅ 3 (Or.inr rfl)))

private theorem c44904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 357 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 169 357 [0, 1, 2, 3, 4, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {1} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 {1} 3 (Or.inr rfl)))

private theorem c44905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 355 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 167 355 [0, 1, 2, 3, 4, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ {3} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 {3} 3 (Or.inr rfl)))

private theorem c44906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 306 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 118 306 [0, 1, 2, 1, 3, 2, 4] (TradeIndex.paint ⟨2,5,4,0⟩ {6} 3) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 {6} 3 (Or.inr rfl)))

private theorem c44907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 292 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 104 292 [0, 1, 2, 1, 0, 2, 1] (TradeIndex.paint ⟨2,5,4,0⟩ ∅ 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 ∅ 2 (Or.inl rfl)))

private theorem c44908 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 322 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 134 322 [0, 1, 2, 3, 0, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {1} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 {1} 2 (Or.inl rfl)))

private theorem c44910 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 294 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 106 294 [0, 1, 2, 1, 0, 2, 3] (TradeIndex.paint ⟨2,5,4,0⟩ {6} 2) (by decide) rfl rfl (by unfold TradeIndex.paint; apply RawFast.eq_blocks; decide +kernel)).mpr ((aux1012.mp p).1 {6} 2 (Or.inl rfl)))

private theorem c44912 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1013 → ¬ v t A B 299 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 111 299 [0, 1, 2, 1, 3, 0, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 2) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1013.mp p).1)

private theorem c44914 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1014 → ¬ v t A B 194 → False := by
  intro p deny
  exact deny ((litPat (t := t) (A := A) (B := B) true 6 194 [0, 1, 0, 1, 2, 3, 1] (TradeIndex.armFace ⟨2,5,4,0⟩ 5) (by decide) rfl rfl (by unfold TradeIndex.armFace TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr (aux1014.mp p).1)

private theorem c44916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1012 → ¬ v t A B 1013 → ¬ v t A B 1014 → ¬ v t A B 1 → False := by
  intro p n0 n1 nb
  rcases (aux1012.mp p).2.2 with hb | hp | hq
  · exact nb ((litPat (t := t) (A := A) (B := B) false 0 1 [0, 1, 0, 1, 2, 0, 1] (TradeIndex.face ⟨2,5,4,0⟩ 1 1 2 1) (by decide) rfl rfl (by unfold TradeIndex.face; apply RawFast.eq_blocks; decide +kernel)).mpr hb)
  · exact n0 (aux1013.mpr hp)
  · exact n1 (aux1014.mpr hq)

private theorem c44925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 22 → ¬ v t A B 3 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 21 2 {0,2,5} {1,3,6} 4 3 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 3] rfl (by decide +kernel))

private theorem c44926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 209 → ¬ v t A B 190 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 0 21 2 {0,2,5} {1,3,6} 4 3 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 3] rfl (by decide +kernel))

private theorem c44927 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 116 → ¬ v t A B 7 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 0 115 6 {1,3,6} {0,2,5} 4 2 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c44928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 303 → ¬ v t A B 194 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 0 115 6 {1,3,6} {0,2,5} 4 2 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 1, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 1, 2, 3, 1] rfl (by decide +kernel))

private theorem c44929 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 23 → ¬ v t A B 13 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 22 12 {0,2,5} {1,4,6} 3 4 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 0, 3] rfl (by decide +kernel))

private theorem c44930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 210 → ¬ v t A B 200 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 10 22 12 {0,2,5} {1,4,6} 3 4 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 0, 3] rfl (by decide +kernel))

private theorem c44931 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 150 → ¬ v t A B 17 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 10 149 16 {1,4,6} {0,2,5} 3 2 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 3, 1] rfl (by decide +kernel))

private theorem c44932 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 337 → ¬ v t A B 204 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 10 149 16 {1,4,6} {0,2,5} 3 2 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 0, 2, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 0, 2, 1, 3, 1] rfl (by decide +kernel))

private theorem c44933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 86 → ¬ v t A B 40 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 37 85 39 {0,3,5} {1,2,6} 4 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c44934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 273 → ¬ v t A B 227 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 37 85 39 {0,3,5} {1,2,6} 4 2 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 3] rfl (by decide +kernel))

private theorem c44935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 62 → ¬ v t A B 44 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 37 61 43 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c44936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 249 → ¬ v t A B 231 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 37 61 43 {1,2,6} {0,3,5} 4 3 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 0, 2, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 2, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 0, 2, 3, 1] rfl (by decide +kernel))

private theorem c44937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 130 → ¬ v t A B 50 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 47 129 49 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c44938 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 317 → ¬ v t A B 237 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 47 129 49 {0,4,5} {1,2,6} 3 2 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 2] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 3] rfl (by decide +kernel))

private theorem c44939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 66 → ¬ v t A B 54 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 47 65 53 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c44940 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 253 → ¬ v t A B 241 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 47 65 53 {1,2,6} {0,4,5} 3 4 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 1, 2, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 1, 2, 0, 3, 1] rfl (by decide +kernel))

private theorem c44941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 87 → ¬ v t A B 77 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 74 86 76 {0,3,5} {1,4,6} 2 4 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 3] rfl (by decide +kernel))

private theorem c44942 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 274 → ¬ v t A B 264 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 74 86 76 {0,3,5} {1,4,6} 2 4 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 3, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 3] rfl (by decide +kernel))

private theorem c44943 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 154 → ¬ v t A B 81 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 74 153 80 {1,4,6} {0,3,5} 2 3 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 3, 1] rfl (by decide +kernel))

private theorem c44944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 341 → ¬ v t A B 268 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 74 153 80 {1,4,6} {0,3,5} 2 3 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 0, 1, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 1, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 0, 1, 3, 1] rfl (by decide +kernel))

private theorem c44945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 131 → ¬ v t A B 104 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 101 130 103 {0,4,5} {1,3,6} 2 3 1 6
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 3] rfl (by decide +kernel))

private theorem c44946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 318 → ¬ v t A B 291 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 101 130 103 {0,4,5} {1,3,6} 2 3 1 6
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 3, 0, 0, 3] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 3] rfl (by decide +kernel))

private theorem c44947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 120 → ¬ v t A B 108 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    0 101 119 107 {1,3,6} {0,4,5} 2 4 0 5
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 3, 1] rfl (by decide +kernel))

private theorem c44948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 307 → ¬ v t A B 295 → False := by
  unfold v Attach35617.val Selector.valuation
  exact UniqueIndex.row h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha ws
    (Selector.aux t A B lookup (rest t A B))
    187 101 119 107 {1,3,6} {0,4,5} 2 4 0 5
    (Or.inr rfl) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    (UniqueIndex.entry [0, 1, 2, 1, 0, 0, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 3, 3, 1] rfl (by decide +kernel))
    (UniqueIndex.entry [0, 1, 2, 1, 0, 3, 1] rfl (by decide +kernel))

private theorem c44949 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := (aux1015.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 21 22 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {0,2,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44950 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux1015.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux1015.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 165 → False := by
  intro p deny
  have mem := ((aux1015.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 164 165 (by decide) rfl [0, 1, 2, 3, 4, 0, 3] rfl {0,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1015 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux1015.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44957 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1016 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux1016.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44958 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1017 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := aux1017.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = {1,4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1018 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := (aux1018.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44962 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1019 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux1019.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44964 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1019 → ¬ v t A B 198 → ¬ v t A B 262 → ¬ v t A B 333 → False := by
  intro p
  have hw := (aux1019.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 2 = Joint.decode 33 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 82 33 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [198, 262, 333] (by decide +kernel) hw

private theorem c44965 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1020 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux1020.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {0,2} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1020 → ¬ v t A B 198 → ¬ v t A B 201 → ¬ v t A B 204 → False := by
  intro p
  have hw := (aux1020.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 5 = Joint.decode 5 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 82 5 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [198, 201, 204] (by decide +kernel) hw

private theorem c44969 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1021 → ¬ v t A B 116 → False := by
  intro p; exact (aux1021.mp p).elim

private theorem c44972 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1021 → ¬ v t A B 33 → False := by
  intro p; exact (aux1021.mp p).elim

private theorem c44976 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1022 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux1022.mp p).1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44979 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1022 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux1022.mp p).1 5 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {0,2} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1022 → ¬ v t A B 124 → False := by
  intro p deny
  exact deny ((litSingle (t := t) (A := A) (B := B) false 123 124 (by decide) rfl [0, 1, 2, 1, 3, 4, 1] rfl {1,3,6} (by unfold matchesSingle; decide +kernel)).mpr (aux1022.mp p).2.2.1)

private theorem c44984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1016 → ¬ v t A B 1017 → ¬ v t A B 1018 → ¬ v t A B 1019 → ¬ v t A B 1020 → ¬ v t A B 1021 → ¬ v t A B 1022 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1016.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1017.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,5} : Finset V), d = 0 ∨ d = 2 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1018.mpr h2)
    · exact n2b (aux1019.mpr h2)
    · exact n2c (aux1020.mpr h2)
  · exact n3b (aux1022.mpr h3)

private theorem c44985 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1023 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux1023.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {0,2,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1023 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := ((aux1023.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1023 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux1023.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44990 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1023 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := ((aux1023.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 1015 → ¬ v t A B 1016 → ¬ v t A B 1023 → ¬ v t A B 22 → False := by
  intro p na1015 na1016 na1023 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 21 22 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {0,2,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1016 (aux1016.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1015 (aux1015.mpr hand)
    · exact na1023 (aux1023.mpr hand)

private theorem c44994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 1015 → ¬ v t A B 1016 → ¬ v t A B 1023 → ¬ v t A B 21 → False := by
  intro p na1015 na1016 na1023 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1016 (aux1016.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1015 (aux1015.mpr hand)
    · exact na1023 (aux1023.mpr hand)

private theorem c44995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 1015 → ¬ v t A B 1016 → ¬ v t A B 1023 → ¬ v t A B 3 → False := by
  intro p na1015 na1016 na1023 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {0,2,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1016 (aux1016.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1015 (aux1015.mpr hand)
    · exact na1023 (aux1023.mpr hand)

private theorem c44996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1024 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := (aux1024.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 21 209 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {0,2,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44997 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1024 → ¬ v t A B 303 → False := by
  intro p deny
  have mem := ((aux1024.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 303 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c44999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1024 → ¬ v t A B 299 → False := by
  intro p deny
  have mem := ((aux1024.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1024 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux1024.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 194 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1024 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux1024.mp p).2.1 5 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 33 221 (by decide) rfl [0, 1, 0, 2, 3, 4, 2] rfl {0,2} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45004 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1025 → ¬ v t A B 208 → False := by
  intro p deny
  have mem := (aux1025.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 20 208 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45005 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1026 → ¬ v t A B 11 → False := by
  intro p deny
  have mem := aux1026.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = {1,4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1027 → ¬ v t A B 355 → False := by
  intro p deny
  have mem := (aux1027.mp p).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 167 355 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1027 → ¬ v t A B 303 → False := by
  intro p deny
  have mem := (aux1027.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 303 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45008 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1027 → ¬ v t A B 11 → ¬ v t A B 78 → ¬ v t A B 150 → False := by
  intro p
  have hw := (aux1027.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 0 = Joint.decode 36 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 82 36 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 36 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 78, 150] (by decide +kernel) hw

private theorem c45011 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1028 → ¬ v t A B 11 → ¬ v t A B 75 → ¬ v t A B 146 → False := by
  intro p
  have hw := (aux1028.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 2 = Joint.decode 33 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 82 33 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 75, 146] (by decide +kernel) hw

private theorem c45012 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := (aux1029.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 220 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {0,2} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1029 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := (aux1029.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 194 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1029 → ¬ v t A B 11 → ¬ v t A B 14 → ¬ v t A B 17 → False := by
  intro p
  have hw := (aux1029.mp p).2.2
  rw [show insert (4 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 82 by decide,
      show ({0,2,5} : Finset V).erase 5 = Joint.decode 5 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 82 5 8)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 14, 17] (by decide +kernel) hw

private theorem c45016 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 303 → False := by
  intro p; exact (aux1030.mp p).elim

private theorem c45020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1030 → ¬ v t A B 194 → False := by
  intro p; exact (aux1030.mp p).elim

private theorem c45023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 303 → False := by
  intro p deny
  have mem := ((aux1031.mp p).1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 303 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1031 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux1031.mp p).1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 194 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1025 → ¬ v t A B 1026 → ¬ v t A B 1027 → ¬ v t A B 1028 → ¬ v t A B 1029 → ¬ v t A B 1030 → ¬ v t A B 1031 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1025.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1026.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,5} : Finset V), d = 0 ∨ d = 2 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1027.mpr h2)
    · exact n2b (aux1028.mpr h2)
    · exact n2c (aux1029.mpr h2)
  · exact n3b (aux1031.mpr h3)

private theorem c45032 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := (aux1032.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 190 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {0,2,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 303 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 303 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 299 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45037 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1032 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := ((aux1032.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 194 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {0,2} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45040 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 1024 → ¬ v t A B 1025 → ¬ v t A B 1032 → ¬ v t A B 209 → False := by
  intro p na1024 na1025 na1032 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 21 209 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {0,2,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1025 (aux1025.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1024 (aux1024.mpr hand)
    · exact na1032 (aux1032.mpr hand)

private theorem c45041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 1024 → ¬ v t A B 1025 → ¬ v t A B 1032 → ¬ v t A B 208 → False := by
  intro p na1024 na1025 na1032 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 20 208 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1025 (aux1025.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1024 (aux1024.mpr hand)
    · exact na1032 (aux1032.mpr hand)

private theorem c45042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 1024 → ¬ v t A B 1025 → ¬ v t A B 1032 → ¬ v t A B 190 → False := by
  intro p na1024 na1025 na1032 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,3,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 2 190 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {0,2,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1025 (aux1025.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1024 (aux1024.mpr hand)
    · exact na1032 (aux1032.mpr hand)

private theorem c45043 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 116 → False := by
  intro p deny
  have mem := (aux1033.mp p).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {1,3,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45044 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := ((aux1033.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 21 22 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux1033.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45047 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux1033.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 167 168 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {1,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux1033.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1033 → v t A B 105 → ¬ v t A B 24 → False := by
  intro p hd deny
  have htr : triple t A {1,3,6} (({0,2,5} : Finset V).erase 0) {4,0} := by
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
        show ({4,0} : Finset V) = {0,4} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 104 105 (by decide) rfl [0, 1, 2, 1, 0, 2, 1] rfl {1,3,6} {2,5} {0,4} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 23 24 (by decide) rfl [0, 1, 0, 2, 3, 0, 4] rfl {0,2,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1033.mp p).2.2 htr))

private theorem c45051 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1034 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := (aux1034.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45052 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1035 → ¬ v t A B 289 → False := by
  intro p deny
  have mem := aux1035.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1036 → ¬ v t A B 165 → False := by
  intro p deny
  have mem := (aux1036.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 164 165 (by decide) rfl [0, 1, 2, 3, 4, 0, 3] rfl {3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45054 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1036 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := (aux1036.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 21 22 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45056 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1037 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux1037.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45058 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1037 → ¬ v t A B 235 → ¬ v t A B 289 → ¬ v t A B 316 → False := by
  intro p
  have hw := (aux1037.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [235, 289, 316] (by decide +kernel) hw

private theorem c45059 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1038 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux1038.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 1, 3, 0, 4] rfl {1,3} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1038 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := (aux1038.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45061 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1038 → ¬ v t A B 289 → ¬ v t A B 290 → ¬ v t A B 291 → False := by
  intro p
  have hw := (aux1038.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 49 10 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [289, 290, 291] (by decide +kernel) hw

private theorem c45062 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1039 → ¬ v t A B 165 → False := by
  intro p; exact (aux1039.mp p).elim

private theorem c45063 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1039 → ¬ v t A B 22 → False := by
  intro p; exact (aux1039.mp p).elim

private theorem c45067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1039 → ¬ v t A B 3 → False := by
  intro p; exact (aux1039.mp p).elim

private theorem c45069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1040 → ¬ v t A B 165 → False := by
  intro p deny
  have mem := ((aux1040.mp p).1 1 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 164 165 (by decide) rfl [0, 1, 2, 3, 4, 0, 3] rfl {3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45070 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1040 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := ((aux1040.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 21 22 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1040 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux1040.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45078 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1034 → ¬ v t A B 1035 → ¬ v t A B 1036 → ¬ v t A B 1037 → ¬ v t A B 1038 → ¬ v t A B 1039 → ¬ v t A B 1040 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1034.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1035.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1036.mpr h2)
    · exact n2b (aux1037.mpr h2)
    · exact n2c (aux1038.mpr h2)
  · exact n3b (aux1040.mpr h3)

private theorem c45079 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 7 → False := by
  intro p deny
  have mem := (aux1041.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45080 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 22 → False := by
  intro p deny
  have mem := ((aux1041.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 21 22 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45082 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := ((aux1041.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45083 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux1041.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {1,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45084 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1041 → ¬ v t A B 3 → False := by
  intro p deny
  have mem := ((aux1041.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 2 3 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45087 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 1033 → ¬ v t A B 1034 → ¬ v t A B 1041 → ¬ v t A B 116 → False := by
  intro p na1033 na1034 na1041 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 115 116 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {1,3,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1034 (aux1034.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1033 (aux1033.mpr hand)
    · exact na1041 (aux1041.mpr hand)

private theorem c45088 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 1033 → ¬ v t A B 1034 → ¬ v t A B 1041 → ¬ v t A B 112 → False := by
  intro p na1033 na1034 na1041 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1034 (aux1034.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1033 (aux1033.mpr hand)
    · exact na1041 (aux1041.mpr hand)

private theorem c45089 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1 → ¬ v t A B 1033 → ¬ v t A B 1034 → ¬ v t A B 1041 → ¬ v t A B 7 → False := by
  intro p na1033 na1034 na1041 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 6 7 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1034 (aux1034.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1033 (aux1033.mpr hand)
    · exact na1041 (aux1041.mpr hand)

private theorem c45090 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → ¬ v t A B 303 → False := by
  intro p deny
  have mem := (aux1042.mp p).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 115 303 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {1,3,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45091 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := ((aux1042.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 21 209 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45094 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → ¬ v t A B 355 → False := by
  intro p deny
  have mem := ((aux1042.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 167 355 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {1,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45095 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux1042.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 190 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45097 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1042 → v t A B 292 → ¬ v t A B 211 → False := by
  intro p hd deny
  have htr : triple t B {1,3,6} (({0,2,5} : Finset V).erase 0) {4,0} := by
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
        show ({4,0} : Finset V) = {0,4} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 104 292 (by decide) rfl [0, 1, 2, 1, 0, 2, 1] rfl {1,3,6} {2,5} {0,4} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 23 211 (by decide) rfl [0, 1, 0, 2, 3, 0, 4] rfl {0,2,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1042.mp p).2.2 htr))

private theorem c45098 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1043 → ¬ v t A B 299 → False := by
  intro p deny
  have mem := (aux1043.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45099 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1044 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := aux1044.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = {0,4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45101 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1045 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := (aux1045.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 21 209 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45102 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1045 → ¬ v t A B 49 → ¬ v t A B 102 → ¬ v t A B 131 → False := by
  intro p
  have hw := (aux1045.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 72 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [49, 102, 131] (by decide +kernel) hw

private theorem c45105 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1046 → ¬ v t A B 48 → ¬ v t A B 102 → ¬ v t A B 129 → False := by
  intro p
  have hw := (aux1046.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 66 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [48, 102, 129] (by decide +kernel) hw

private theorem c45106 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1047 → ¬ v t A B 302 → False := by
  intro p deny
  have mem := (aux1047.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 302 (by decide) rfl [0, 1, 2, 1, 3, 0, 4] rfl {1,3} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45107 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1047 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := (aux1047.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 190 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45108 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1047 → ¬ v t A B 102 → ¬ v t A B 103 → ¬ v t A B 104 → False := by
  intro p
  have hw := (aux1047.mp p).2.2
  rw [show insert (4 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 49 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 10 4)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [102, 103, 104] (by decide +kernel) hw

private theorem c45110 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1048 → ¬ v t A B 209 → False := by
  intro p; exact (aux1048.mp p).elim

private theorem c45114 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1048 → ¬ v t A B 190 → False := by
  intro p; exact (aux1048.mp p).elim

private theorem c45117 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := ((aux1049.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 21 209 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45121 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1049 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux1049.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 190 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45125 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1043 → ¬ v t A B 1044 → ¬ v t A B 1045 → ¬ v t A B 1046 → ¬ v t A B 1047 → ¬ v t A B 1048 → ¬ v t A B 1049 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1043.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1044.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1045.mpr h2)
    · exact n2b (aux1046.mpr h2)
    · exact n2c (aux1047.mpr h2)
  · exact n3b (aux1049.mpr h3)

private theorem c45126 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 194 → False := by
  intro p deny
  have mem := (aux1050.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 6 194 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45127 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 209 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 21 209 (by decide) rfl [0, 1, 0, 2, 3, 0, 2] rfl {3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45128 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 221 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 1 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 33 221 (by decide) rfl [0, 1, 0, 2, 3, 4, 2] rfl {3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45130 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 220 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {1,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45131 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1050 → ¬ v t A B 190 → False := by
  intro p deny
  have mem := ((aux1050.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 2 190 (by decide) rfl [0, 1, 0, 1, 2, 0, 3] rfl {1,3} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45134 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 1042 → ¬ v t A B 1043 → ¬ v t A B 1050 → ¬ v t A B 303 → False := by
  intro p na1042 na1043 na1050 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 115 303 (by decide) rfl [0, 1, 2, 1, 3, 2, 1] rfl {1,3,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1043 (aux1043.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1042 (aux1042.mpr hand)
    · exact na1050 (aux1050.mpr hand)

private theorem c45135 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 1042 → ¬ v t A B 1043 → ¬ v t A B 1050 → ¬ v t A B 299 → False := by
  intro p na1042 na1043 na1050 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1043 (aux1043.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1042 (aux1042.mpr hand)
    · exact na1050 (aux1050.mpr hand)

private theorem c45136 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 188 → ¬ v t A B 1042 → ¬ v t A B 1043 → ¬ v t A B 1050 → ¬ v t A B 194 → False := by
  intro p na1042 na1043 na1050 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,2,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 6 194 (by decide) rfl [0, 1, 0, 1, 2, 3, 1] rfl {1,3,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1043 (aux1043.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1042 (aux1042.mpr hand)
    · exact na1050 (aux1050.mpr hand)

private theorem c45137 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := (aux1051.mp p).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 22 23 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {0,2,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45138 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux1051.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 149 150 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45139 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := ((aux1051.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
      show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 170 171 (by decide) rfl [0, 1, 2, 3, 4, 2, 4] rfl {2,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45140 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux1051.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45141 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := ((aux1051.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 165 166 (by decide) rfl [0, 1, 2, 3, 4, 0, 4] rfl {0,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45142 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux1051.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 16 17 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45144 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1051 → v t A B 2 → ¬ v t A B 158 → False := by
  intro p hd deny
  have htr : triple t A {0,2,5} (({1,4,6} : Finset V).erase 1) {3,1} := by
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
        show ({3,1} : Finset V) = {1,3} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 1 2 (by decide) rfl [0, 1, 0, 1, 2, 0, 2] rfl {0,2,5} {4,6} {1,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 157 158 (by decide) rfl [0, 1, 2, 3, 1, 4, 1] rfl {1,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1051.mp p).2.2 htr))

private theorem c45145 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1052 → ¬ v t A B 21 → False := by
  intro p deny
  have mem := (aux1052.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45146 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1053 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := aux1053.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = {1,3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45147 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1054 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := (aux1054.mp p).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 167 168 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45148 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1054 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := (aux1054.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 149 150 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45150 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux1055.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45151 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1055 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux1055.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45152 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1055 → ¬ v t A B 188 → ¬ v t A B 289 → ¬ v t A B 299 → False := by
  intro p
  have hw := (aux1055.mp p).2.2
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 74 by decide,
      show ({0,2,5} : Finset V).erase 2 = Joint.decode 33 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 74 33 16)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 289, 299] (by decide +kernel) hw

private theorem c45153 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1056 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := (aux1056.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {0,2} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45154 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1056 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := (aux1056.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 16 17 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45155 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1056 → ¬ v t A B 188 → ¬ v t A B 191 → ¬ v t A B 194 → False := by
  intro p
  have hw := (aux1056.mp p).2.2
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 74 by decide,
      show ({0,2,5} : Finset V).erase 5 = Joint.decode 5 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 74 5 16)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 5 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 191, 194] (by decide +kernel) hw

private theorem c45156 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1057 → ¬ v t A B 168 → False := by
  intro p; exact (aux1057.mp p).elim

private theorem c45157 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1057 → ¬ v t A B 150 → False := by
  intro p; exact (aux1057.mp p).elim

private theorem c45158 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1057 → ¬ v t A B 163 → False := by
  intro p; exact (aux1057.mp p).elim

private theorem c45161 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1057 → ¬ v t A B 17 → False := by
  intro p; exact (aux1057.mp p).elim

private theorem c45163 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux1058.mp p).1 0 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 167 168 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45164 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux1058.mp p).1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 149 150 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45165 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := ((aux1058.mp p).1 2 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45168 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1058 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux1058.mp p).1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 16 17 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45172 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1052 → ¬ v t A B 1053 → ¬ v t A B 1054 → ¬ v t A B 1055 → ¬ v t A B 1056 → ¬ v t A B 1057 → ¬ v t A B 1058 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1052.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1053.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,5} : Finset V), d = 0 ∨ d = 2 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1054.mpr h2)
    · exact n2b (aux1055.mpr h2)
    · exact n2c (aux1056.mpr h2)
  · exact n3b (aux1058.mpr h3)

private theorem c45173 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux1059.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 12 13 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {0,2,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45174 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 149 150 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45175 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 0 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide,
      show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 152 153 (by decide) rfl [0, 1, 2, 3, 1, 2, 4] rfl {2,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45176 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45177 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 149 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 148 149 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {0,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45178 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1059 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := ((aux1059.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 16 17 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45181 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 1051 → ¬ v t A B 1052 → ¬ v t A B 1059 → ¬ v t A B 23 → False := by
  intro p na1051 na1052 na1059 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 22 23 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {0,2,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1052 (aux1052.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1051 (aux1051.mpr hand)
    · exact na1059 (aux1059.mpr hand)

private theorem c45182 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 1051 → ¬ v t A B 1052 → ¬ v t A B 1059 → ¬ v t A B 21 → False := by
  intro p na1051 na1052 na1059 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 20 21 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1052 (aux1052.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1051 (aux1051.mpr hand)
    · exact na1059 (aux1059.mpr hand)

private theorem c45183 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 1051 → ¬ v t A B 1052 → ¬ v t A B 1059 → ¬ v t A B 13 → False := by
  intro p na1051 na1052 na1059 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 12 13 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {0,2,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1052 (aux1052.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1051 (aux1051.mpr hand)
    · exact na1059 (aux1059.mpr hand)

private theorem c45185 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1060 → ¬ v t A B 337 → False := by
  intro p deny
  have mem := ((aux1060.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 149 337 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45187 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1060 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := ((aux1060.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45189 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1060 → ¬ v t A B 204 → False := by
  intro p deny
  have mem := ((aux1060.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 16 204 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45191 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1060 → v t A B 189 → ¬ v t A B 345 → False := by
  intro p hd deny
  have htr : triple t B {0,2,5} (({1,4,6} : Finset V).erase 1) {3,1} := by
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
        show ({3,1} : Finset V) = {1,3} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 1 189 (by decide) rfl [0, 1, 0, 1, 2, 0, 2] rfl {0,2,5} {4,6} {1,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 157 345 (by decide) rfl [0, 1, 2, 3, 1, 4, 1] rfl {1,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1060.mp p).2.2 htr))

private theorem c45192 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1061 → ¬ v t A B 208 → False := by
  intro p deny
  have mem := (aux1061.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 20 208 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45193 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1062 → ¬ v t A B 1 → False := by
  intro p deny
  have mem := aux1062.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = {1,3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {0,2,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45195 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1063 → ¬ v t A B 337 → False := by
  intro p deny
  have mem := (aux1063.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 149 337 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45199 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1064 → ¬ v t A B 1 → ¬ v t A B 102 → ¬ v t A B 112 → False := by
  intro p
  have hw := (aux1064.mp p).2.2
  rw [show insert (3 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 74 by decide,
      show ({0,2,5} : Finset V).erase 2 = Joint.decode 33 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 74 33 16)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 102, 112] (by decide +kernel) hw

private theorem c45200 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := (aux1065.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 220 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {0,2} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45201 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1065 → ¬ v t A B 204 → False := by
  intro p deny
  have mem := (aux1065.mp p).2.1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 16 204 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45204 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1066 → ¬ v t A B 337 → False := by
  intro p; exact (aux1066.mp p).elim

private theorem c45207 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1066 → ¬ v t A B 220 → False := by
  intro p; exact (aux1066.mp p).elim

private theorem c45208 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1066 → ¬ v t A B 204 → False := by
  intro p; exact (aux1066.mp p).elim

private theorem c45211 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1067 → ¬ v t A B 337 → False := by
  intro p deny
  have mem := ((aux1067.mp p).1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 149 337 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45214 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1067 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := ((aux1067.mp p).1 5 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 220 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {0,2} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45215 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1067 → ¬ v t A B 204 → False := by
  intro p deny
  have mem := ((aux1067.mp p).1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 16 204 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45219 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1061 → ¬ v t A B 1062 → ¬ v t A B 1063 → ¬ v t A B 1064 → ¬ v t A B 1065 → ¬ v t A B 1066 → ¬ v t A B 1067 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1061.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1062.mpr h1)
  · have hcases : ∀ d ∈ ({0,2,5} : Finset V), d = 0 ∨ d = 2 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1063.mpr h2)
    · exact n2b (aux1064.mpr h2)
    · exact n2c (aux1065.mpr h2)
  · exact n3b (aux1067.mpr h3)

private theorem c45220 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1068 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := (aux1068.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 12 200 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {0,2,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45221 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1068 → ¬ v t A B 337 → False := by
  intro p deny
  have mem := ((aux1068.mp p).2.1 0 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 149 337 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45223 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1068 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := ((aux1068.mp p).2.1 2 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45224 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1068 → ¬ v t A B 336 → False := by
  intro p deny
  have mem := ((aux1068.mp p).2.1 2 (by decide)).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide,
      show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 148 336 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {0,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45225 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1068 → ¬ v t A B 204 → False := by
  intro p deny
  have mem := ((aux1068.mp p).2.1 5 (by decide)).2
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 16 204 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {0,2} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45228 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 1060 → ¬ v t A B 1061 → ¬ v t A B 1068 → ¬ v t A B 210 → False := by
  intro p na1060 na1061 na1068 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 22 210 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {0,2,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1061 (aux1061.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1060 (aux1060.mpr hand)
    · exact na1068 (aux1068.mpr hand)

private theorem c45229 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 1060 → ¬ v t A B 1061 → ¬ v t A B 1068 → ¬ v t A B 208 → False := by
  intro p na1060 na1061 na1068 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 20 208 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {0,2,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1061 (aux1061.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1060 (aux1060.mpr hand)
    · exact na1068 (aux1068.mpr hand)

private theorem c45230 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 1060 → ¬ v t A B 1061 → ¬ v t A B 1068 → ¬ v t A B 200 → False := by
  intro p na1060 na1061 na1068 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,2,5} {1,4,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {0,2,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 12 200 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {0,2,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1061 (aux1061.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1060 (aux1060.mpr hand)
    · exact na1068 (aux1068.mpr hand)

private theorem c45231 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 150 → False := by
  intro p deny
  have mem := (aux1069.mp p).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 149 150 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {1,4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45232 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux1069.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 22 23 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45233 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 171 → False := by
  intro p deny
  have mem := ((aux1069.mp p).2.1 1 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
      show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 170 171 (by decide) rfl [0, 1, 2, 3, 4, 2, 4] rfl {4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45235 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 168 → False := by
  intro p deny
  have mem := ((aux1069.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 167 168 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {1,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45236 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux1069.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 12 13 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45237 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1069 → ¬ v t A B 153 → False := by
  intro p deny
  have mem := ((aux1069.mp p).2.1 6 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 152 153 (by decide) rfl [0, 1, 2, 3, 1, 2, 4] rfl {1,4} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45239 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1070 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux1070.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45240 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1071 → ¬ v t A B 262 → False := by
  intro p deny
  have mem := aux1071.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = {0,3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45241 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1072 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := (aux1072.mp p).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 165 166 (by decide) rfl [0, 1, 2, 3, 4, 0, 4] rfl {4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45242 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1072 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := (aux1072.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 22 23 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45243 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1072 → ¬ v t A B 226 → ¬ v t A B 262 → ¬ v t A B 274 → False := by
  intro p
  have hw := (aux1072.mp p).2.2
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 41 by decide,
      show ({1,4,6} : Finset V).erase 1 = Joint.decode 80 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 41 80 4)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [226, 262, 274] (by decide +kernel) hw

private theorem c45244 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1073 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux1073.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45246 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1073 → ¬ v t A B 225 → ¬ v t A B 262 → ¬ v t A B 272 → False := by
  intro p
  have hw := (aux1073.mp p).2.2
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 41 by decide,
      show ({1,4,6} : Finset V).erase 4 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 41 66 4)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 262, 272] (by decide +kernel) hw

private theorem c45247 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1074 → ¬ v t A B 149 → False := by
  intro p deny
  have mem := (aux1074.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 148 149 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {1,4} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45248 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1074 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := (aux1074.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 12 13 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45249 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1074 → ¬ v t A B 262 → ¬ v t A B 263 → ¬ v t A B 264 → False := by
  intro p
  have hw := (aux1074.mp p).2.2
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 41 by decide,
      show ({1,4,6} : Finset V).erase 6 = Joint.decode 18 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 41 18 4)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [262, 263, 264] (by decide +kernel) hw

private theorem c45251 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1075 → ¬ v t A B 23 → False := by
  intro p; exact (aux1075.mp p).elim

private theorem c45254 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1075 → ¬ v t A B 149 → False := by
  intro p; exact (aux1075.mp p).elim

private theorem c45255 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1075 → ¬ v t A B 13 → False := by
  intro p; exact (aux1075.mp p).elim

private theorem c45258 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1076 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux1076.mp p).1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 22 23 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45261 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1076 → ¬ v t A B 149 → False := by
  intro p deny
  have mem := ((aux1076.mp p).1 6 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 148 149 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {1,4} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45262 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1076 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux1076.mp p).1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 12 13 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45266 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1070 → ¬ v t A B 1071 → ¬ v t A B 1072 → ¬ v t A B 1073 → ¬ v t A B 1074 → ¬ v t A B 1075 → ¬ v t A B 1076 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1070.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1071.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,6} : Finset V), d = 1 ∨ d = 4 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1072.mpr h2)
    · exact n2b (aux1073.mpr h2)
    · exact n2c (aux1074.mpr h2)
  · exact n3b (aux1076.mpr h3)

private theorem c45267 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1077 → ¬ v t A B 17 → False := by
  intro p deny
  have mem := (aux1077.mp p).1
  rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 16 17 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45268 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1077 → ¬ v t A B 23 → False := by
  intro p deny
  have mem := ((aux1077.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 22 23 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45271 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1077 → ¬ v t A B 33 → False := by
  intro p deny
  have mem := ((aux1077.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 32 33 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {1,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45272 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1077 → ¬ v t A B 13 → False := by
  intro p deny
  have mem := ((aux1077.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 12 13 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45275 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 1069 → ¬ v t A B 1070 → ¬ v t A B 1077 → ¬ v t A B 150 → False := by
  intro p na1069 na1070 na1077 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 149 150 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {1,4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1070 (aux1070.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1069 (aux1069.mpr hand)
    · exact na1077 (aux1077.mpr hand)

private theorem c45276 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 1069 → ¬ v t A B 1070 → ¬ v t A B 1077 → ¬ v t A B 146 → False := by
  intro p na1069 na1070 na1077 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1070 (aux1070.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1069 (aux1069.mpr hand)
    · exact na1077 (aux1077.mpr hand)

private theorem c45277 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 11 → ¬ v t A B 1069 → ¬ v t A B 1070 → ¬ v t A B 1077 → ¬ v t A B 17 → False := by
  intro p na1069 na1070 na1077 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 16 17 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1070 (aux1070.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1069 (aux1069.mpr hand)
    · exact na1077 (aux1077.mpr hand)

private theorem c45278 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1078 → ¬ v t A B 337 → False := by
  intro p deny
  have mem := (aux1078.mp p).1
  rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 149 337 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {1,4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45279 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1078 → ¬ v t A B 210 → False := by
  intro p deny
  have mem := ((aux1078.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 22 210 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45281 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1078 → ¬ v t A B 208 → False := by
  intro p deny
  have mem := ((aux1078.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 20 208 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45282 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1078 → ¬ v t A B 355 → False := by
  intro p deny
  have mem := ((aux1078.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 167 355 (by decide) rfl [0, 1, 2, 3, 4, 2, 1] rfl {1,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45283 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1078 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := ((aux1078.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 12 200 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45286 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1079 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := (aux1079.mp p).1
  rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45287 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1080 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := aux1080.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = {0,3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45289 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1081 → ¬ v t A B 210 → False := by
  intro p deny
  have mem := (aux1081.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 22 210 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45290 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1081 → ¬ v t A B 39 → ¬ v t A B 75 → ¬ v t A B 87 → False := by
  intro p
  have hw := (aux1081.mp p).2.2
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 41 by decide,
      show ({1,4,6} : Finset V).erase 1 = Joint.decode 80 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 80 4)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [39, 75, 87] (by decide +kernel) hw

private theorem c45293 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1082 → ¬ v t A B 38 → ¬ v t A B 75 → ¬ v t A B 85 → False := by
  intro p
  have hw := (aux1082.mp p).2.2
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 41 by decide,
      show ({1,4,6} : Finset V).erase 4 = Joint.decode 66 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 66 4)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 75, 85] (by decide +kernel) hw

private theorem c45294 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1083 → ¬ v t A B 336 → False := by
  intro p deny
  have mem := (aux1083.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 148 336 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {1,4} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45296 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1083 → ¬ v t A B 75 → ¬ v t A B 76 → ¬ v t A B 77 → False := by
  intro p
  have hw := (aux1083.mp p).2.2
  rw [show insert (3 : V) (({0,2,5} : Finset V).erase 2) = Joint.decode 41 by decide,
      show ({1,4,6} : Finset V).erase 6 = Joint.decode 18 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 18 4)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [75, 76, 77] (by decide +kernel) hw

private theorem c45298 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1084 → ¬ v t A B 210 → False := by
  intro p; exact (aux1084.mp p).elim

private theorem c45301 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1084 → ¬ v t A B 336 → False := by
  intro p; exact (aux1084.mp p).elim

private theorem c45305 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1085 → ¬ v t A B 210 → False := by
  intro p deny
  have mem := ((aux1085.mp p).1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 22 210 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45308 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1085 → ¬ v t A B 336 → False := by
  intro p deny
  have mem := ((aux1085.mp p).1 6 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 148 336 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {1,4} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45313 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1079 → ¬ v t A B 1080 → ¬ v t A B 1081 → ¬ v t A B 1082 → ¬ v t A B 1083 → ¬ v t A B 1084 → ¬ v t A B 1085 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1079.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1080.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,6} : Finset V), d = 1 ∨ d = 4 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1081.mpr h2)
    · exact n2b (aux1082.mpr h2)
    · exact n2c (aux1083.mpr h2)
  · exact n3b (aux1085.mpr h3)

private theorem c45315 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1086 → ¬ v t A B 210 → False := by
  intro p deny
  have mem := ((aux1086.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 22 210 (by decide) rfl [0, 1, 0, 2, 3, 0, 3] rfl {4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45317 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1086 → ¬ v t A B 208 → False := by
  intro p deny
  have mem := ((aux1086.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 20 208 (by decide) rfl [0, 1, 0, 2, 3, 0, 1] rfl {1,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45318 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1086 → ¬ v t A B 220 → False := by
  intro p deny
  have mem := ((aux1086.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 32 220 (by decide) rfl [0, 1, 0, 2, 3, 4, 1] rfl {1,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45319 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1086 → ¬ v t A B 200 → False := by
  intro p deny
  have mem := ((aux1086.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 12 200 (by decide) rfl [0, 1, 0, 2, 1, 0, 3] rfl {1,4} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45321 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1086 → v t A B 201 → ¬ v t A B 211 → False := by
  intro p hd deny
  have htr : triple t B {1,4,6} (({0,2,5} : Finset V).erase 5) {3,5} := by
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide,
        show ({3,5} : Finset V) = {3,5} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 13 201 (by decide) rfl [0, 1, 0, 2, 1, 2, 1] rfl {1,4,6} {0,2} {3,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 23 211 (by decide) rfl [0, 1, 0, 2, 3, 0, 4] rfl {0,2,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1086.mp p).2.2 htr))

private theorem c45322 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 1078 → ¬ v t A B 1079 → ¬ v t A B 1086 → ¬ v t A B 337 → False := by
  intro p na1078 na1079 na1086 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,2,5} : Finset V).erase 0 = {2,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 149 337 (by decide) rfl [0, 1, 2, 3, 1, 2, 1] rfl {1,4,6} {2,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1079 (aux1079.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1078 (aux1078.mpr hand)
    · exact na1086 (aux1086.mpr hand)

private theorem c45323 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 1078 → ¬ v t A B 1079 → ¬ v t A B 1086 → ¬ v t A B 333 → False := by
  intro p na1078 na1079 na1086 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({0,2,5} : Finset V).erase 2 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1079 (aux1079.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1078 (aux1078.mpr hand)
    · exact na1086 (aux1086.mpr hand)

private theorem c45324 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 198 → ¬ v t A B 1078 → ¬ v t A B 1079 → ¬ v t A B 1086 → ¬ v t A B 204 → False := by
  intro p na1078 na1079 na1086 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,2,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,2,5} : Finset V).erase 5 = {0,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 16 204 (by decide) rfl [0, 1, 0, 2, 1, 3, 1] rfl {1,4,6} {0,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,2,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1079 (aux1079.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,2,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1078 (aux1078.mpr hand)
    · exact na1086 (aux1086.mpr hand)

private theorem c45325 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1087 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux1087.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45326 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1087 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := ((aux1087.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 61 62 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45327 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1087 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux1087.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 173 174 (by decide) rfl [0, 1, 2, 3, 4, 3, 2] rfl {3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45328 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1087 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux1087.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45330 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1087 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux1087.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45333 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1088 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux1088.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45334 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1089 → ¬ v t A B 262 → False := by
  intro p deny
  have mem := aux1089.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = {1,4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45335 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1090 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := (aux1090.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 172 173 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45336 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1090 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := (aux1090.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 61 62 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45337 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1090 → ¬ v t A B 201 → ¬ v t A B 262 → ¬ v t A B 341 → False := by
  intro p
  have hw := (aux1090.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 82 by decide,
      show ({0,3,5} : Finset V).erase 0 = Joint.decode 40 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 82 40 4)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [201, 262, 341] (by decide +kernel) hw

private theorem c45340 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1091 → ¬ v t A B 198 → ¬ v t A B 262 → ¬ v t A B 333 → False := by
  intro p
  have hw := (aux1091.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 82 by decide,
      show ({0,3,5} : Finset V).erase 3 = Joint.decode 33 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 82 33 4)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [198, 262, 333] (by decide +kernel) hw

private theorem c45341 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1092 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := (aux1092.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 96 97 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {0,3} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45342 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1092 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := (aux1092.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45343 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1092 → ¬ v t A B 262 → ¬ v t A B 265 → ¬ v t A B 268 → False := by
  intro p
  have hw := (aux1092.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 82 by decide,
      show ({0,3,5} : Finset V).erase 5 = Joint.decode 9 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 82 9 4)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [262, 265, 268] (by decide +kernel) hw

private theorem c45344 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 173 → False := by
  intro p; exact (aux1093.mp p).elim

private theorem c45345 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 62 → False := by
  intro p; exact (aux1093.mp p).elim

private theorem c45348 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 97 → False := by
  intro p; exact (aux1093.mp p).elim

private theorem c45349 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1093 → ¬ v t A B 44 → False := by
  intro p; exact (aux1093.mp p).elim

private theorem c45351 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1094 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux1094.mp p).1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 172 173 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45352 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1094 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := ((aux1094.mp p).1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 61 62 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45355 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1094 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := ((aux1094.mp p).1 5 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 96 97 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {0,3} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45356 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1094 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux1094.mp p).1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45360 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1088 → ¬ v t A B 1089 → ¬ v t A B 1090 → ¬ v t A B 1091 → ¬ v t A B 1092 → ¬ v t A B 1093 → ¬ v t A B 1094 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1088.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1089.mpr h1)
  · have hcases : ∀ d ∈ ({0,3,5} : Finset V), d = 0 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1090.mpr h2)
    · exact n2b (aux1091.mpr h2)
    · exact n2c (aux1092.mpr h2)
  · exact n3b (aux1094.mpr h3)

private theorem c45362 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := ((aux1095.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 61 62 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45363 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux1095.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 64 65 (by decide) rfl [0, 1, 1, 2, 3, 2, 4] rfl {3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45364 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux1095.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45365 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux1095.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 60 61 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45366 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := ((aux1095.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45368 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1095 → v t A B 39 → ¬ v t A B 70 → False := by
  intro p hd deny
  have htr : triple t A {0,3,5} (({1,2,6} : Finset V).erase 6) {4,6} := by
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
        show ({4,6} : Finset V) = {4,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 38 39 (by decide) rfl [0, 1, 1, 0, 2, 0, 2] rfl {0,3,5} {1,2} {4,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 69 70 (by decide) rfl [0, 1, 1, 2, 3, 4, 1] rfl {1,2,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1095.mp p).2.2 htr))

private theorem c45369 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 1087 → ¬ v t A B 1088 → ¬ v t A B 1095 → ¬ v t A B 86 → False := by
  intro p na1087 na1088 na1095 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1088 (aux1088.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1087 (aux1087.mpr hand)
    · exact na1095 (aux1095.mpr hand)

private theorem c45370 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 1087 → ¬ v t A B 1088 → ¬ v t A B 1095 → ¬ v t A B 85 → False := by
  intro p na1087 na1088 na1095 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1088 (aux1088.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1087 (aux1087.mpr hand)
    · exact na1095 (aux1095.mpr hand)

private theorem c45371 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 1087 → ¬ v t A B 1088 → ¬ v t A B 1095 → ¬ v t A B 40 → False := by
  intro p na1087 na1088 na1095 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 39 40 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1088 (aux1088.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1087 (aux1087.mpr hand)
    · exact na1095 (aux1095.mpr hand)

private theorem c45372 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1096 → ¬ v t A B 273 → False := by
  intro p deny
  have mem := (aux1096.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 85 273 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45373 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1096 → ¬ v t A B 249 → False := by
  intro p deny
  have mem := ((aux1096.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 61 249 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45374 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1096 → ¬ v t A B 361 → False := by
  intro p deny
  have mem := ((aux1096.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 173 361 (by decide) rfl [0, 1, 2, 3, 4, 3, 2] rfl {3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45375 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1096 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux1096.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45377 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1096 → ¬ v t A B 231 → False := by
  intro p deny
  have mem := ((aux1096.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 231 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45380 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1097 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := (aux1097.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45381 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1098 → ¬ v t A B 75 → False := by
  intro p deny
  have mem := aux1098.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = {1,4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45383 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1099 → ¬ v t A B 249 → False := by
  intro p deny
  have mem := (aux1099.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 61 249 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45385 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1100 → ¬ v t A B 350 → False := by
  intro p deny
  have mem := (aux1100.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 162 350 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45386 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1100 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := (aux1100.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45387 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1100 → ¬ v t A B 11 → ¬ v t A B 75 → ¬ v t A B 146 → False := by
  intro p
  have hw := (aux1100.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 82 by decide,
      show ({0,3,5} : Finset V).erase 3 = Joint.decode 33 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 82 33 4)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [11, 75, 146] (by decide +kernel) hw

private theorem c45390 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1101 → ¬ v t A B 75 → ¬ v t A B 78 → ¬ v t A B 81 → False := by
  intro p
  have hw := (aux1101.mp p).2.2
  rw [show insert (4 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 82 by decide,
      show ({0,3,5} : Finset V).erase 5 = Joint.decode 9 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 82 9 4)
    (fun q => Joint.decode 82 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 82).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [75, 78, 81] (by decide +kernel) hw

private theorem c45392 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1102 → ¬ v t A B 249 → False := by
  intro p; exact (aux1102.mp p).elim

private theorem c45399 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1103 → ¬ v t A B 249 → False := by
  intro p deny
  have mem := ((aux1103.mp p).1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 61 249 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45407 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1097 → ¬ v t A B 1098 → ¬ v t A B 1099 → ¬ v t A B 1100 → ¬ v t A B 1101 → ¬ v t A B 1102 → ¬ v t A B 1103 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1097.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1098.mpr h1)
  · have hcases : ∀ d ∈ ({0,3,5} : Finset V), d = 0 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1099.mpr h2)
    · exact n2b (aux1100.mpr h2)
    · exact n2c (aux1101.mpr h2)
  · exact n3b (aux1103.mpr h3)

private theorem c45408 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1104 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := (aux1104.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 39 227 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45409 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1104 → ¬ v t A B 249 → False := by
  intro p deny
  have mem := ((aux1104.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 61 249 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45410 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1104 → ¬ v t A B 252 → False := by
  intro p deny
  have mem := ((aux1104.mp p).2.1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 64 252 (by decide) rfl [0, 1, 1, 2, 3, 2, 4] rfl {3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45411 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1104 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux1104.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45412 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1104 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := ((aux1104.mp p).2.1 3 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 60 248 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45413 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1104 → ¬ v t A B 231 → False := by
  intro p deny
  have mem := ((aux1104.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 231 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {0,3} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45416 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 1096 → ¬ v t A B 1097 → ¬ v t A B 1104 → ¬ v t A B 273 → False := by
  intro p na1096 na1097 na1104 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 85 273 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {0,3,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1097 (aux1097.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1096 (aux1096.mpr hand)
    · exact na1104 (aux1104.mpr hand)

private theorem c45417 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 1096 → ¬ v t A B 1097 → ¬ v t A B 1104 → ¬ v t A B 272 → False := by
  intro p na1096 na1097 na1104 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1097 (aux1097.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1096 (aux1096.mpr hand)
    · exact na1104 (aux1104.mpr hand)

private theorem c45418 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 1096 → ¬ v t A B 1097 → ¬ v t A B 1104 → ¬ v t A B 227 → False := by
  intro p na1096 na1097 na1104 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,2,6} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 39 227 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {0,3,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1097 (aux1097.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 4 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1096 (aux1096.mpr hand)
    · exact na1104 (aux1104.mpr hand)

private theorem c45419 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 62 → False := by
  intro p deny
  have mem := (aux1105.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 61 62 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45420 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux1105.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45421 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 174 → False := by
  intro p deny
  have mem := ((aux1105.mp p).2.1 1 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 173 174 (by decide) rfl [0, 1, 2, 3, 4, 3, 2] rfl {2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45422 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1105.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45423 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux1105.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 172 173 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {1,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45424 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 40 → False := by
  intro p deny
  have mem := ((aux1105.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 39 40 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45425 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1105 → ¬ v t A B 65 → False := by
  intro p deny
  have mem := ((aux1105.mp p).2.1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 64 65 (by decide) rfl [0, 1, 1, 2, 3, 2, 4] rfl {1,2} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45427 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1106 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := (aux1106.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45428 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1107 → ¬ v t A B 235 → False := by
  intro p deny
  have mem := aux1107.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = {0,4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45430 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1108 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := (aux1108.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45431 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1108 → ¬ v t A B 235 → ¬ v t A B 290 → ¬ v t A B 317 → False := by
  intro p
  have hw := (aux1108.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 1 = Joint.decode 68 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 49 68 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [235, 290, 317] (by decide +kernel) hw

private theorem c45434 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1109 → ¬ v t A B 235 → ¬ v t A B 289 → ¬ v t A B 316 → False := by
  intro p
  have hw := (aux1109.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 2 = Joint.decode 66 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 49 66 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [235, 289, 316] (by decide +kernel) hw

private theorem c45435 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1110 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := (aux1110.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 60 61 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45437 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1110 → ¬ v t A B 235 → ¬ v t A B 236 → ¬ v t A B 237 → False := by
  intro p
  have hw := (aux1110.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 49 6 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [235, 236, 237] (by decide +kernel) hw

private theorem c45439 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1111 → ¬ v t A B 86 → False := by
  intro p; exact (aux1111.mp p).elim

private theorem c45442 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1111 → ¬ v t A B 61 → False := by
  intro p; exact (aux1111.mp p).elim

private theorem c45446 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1112 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux1112.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45449 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1112 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := ((aux1112.mp p).1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 60 61 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45454 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1106 → ¬ v t A B 1107 → ¬ v t A B 1108 → ¬ v t A B 1109 → ¬ v t A B 1110 → ¬ v t A B 1111 → ¬ v t A B 1112 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1106.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1107.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1108.mpr h2)
    · exact n2b (aux1109.mpr h2)
    · exact n2c (aux1110.mpr h2)
  · exact n3b (aux1112.mpr h3)

private theorem c45455 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1113 → ¬ v t A B 44 → False := by
  intro p deny
  have mem := (aux1113.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45456 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1113 → ¬ v t A B 86 → False := by
  intro p deny
  have mem := ((aux1113.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 85 86 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45458 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1113 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1113.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45459 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1113 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := ((aux1113.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 96 97 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {1,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45460 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1113 → ¬ v t A B 40 → False := by
  intro p deny
  have mem := ((aux1113.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 39 40 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45463 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 1105 → ¬ v t A B 1106 → ¬ v t A B 1113 → ¬ v t A B 62 → False := by
  intro p na1105 na1106 na1113 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 61 62 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1106 (aux1106.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1105 (aux1105.mpr hand)
    · exact na1113 (aux1113.mpr hand)

private theorem c45464 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 1105 → ¬ v t A B 1106 → ¬ v t A B 1113 → ¬ v t A B 58 → False := by
  intro p na1105 na1106 na1113 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1106 (aux1106.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1105 (aux1105.mpr hand)
    · exact na1113 (aux1113.mpr hand)

private theorem c45465 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 38 → ¬ v t A B 1105 → ¬ v t A B 1106 → ¬ v t A B 1113 → ¬ v t A B 44 → False := by
  intro p na1105 na1106 na1113 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 43 44 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1106 (aux1106.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1105 (aux1105.mpr hand)
    · exact na1113 (aux1113.mpr hand)

private theorem c45466 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1114 → ¬ v t A B 249 → False := by
  intro p deny
  have mem := (aux1114.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 61 249 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45467 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1114 → ¬ v t A B 273 → False := by
  intro p deny
  have mem := ((aux1114.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 85 273 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45469 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1114 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := ((aux1114.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45471 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1114 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := ((aux1114.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 39 227 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45473 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1114 → v t A B 238 → ¬ v t A B 275 → False := by
  intro p hd deny
  have htr : triple t B {1,2,6} (({0,3,5} : Finset V).erase 0) {4,0} := by
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
        show ({4,0} : Finset V) = {0,4} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 50 238 (by decide) rfl [0, 1, 1, 2, 0, 2, 1] rfl {1,2,6} {3,5} {0,4} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 87 275 (by decide) rfl [0, 1, 2, 0, 3, 0, 4] rfl {0,3,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1114.mp p).2.2 htr))

private theorem c45474 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1115 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := (aux1115.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45475 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1116 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := aux1116.mp p
  unfold endC1 at mem
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = {0,4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45476 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1117 → ¬ v t A B 351 → False := by
  intro p deny
  have mem := (aux1117.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 163 351 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45477 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1117 → ¬ v t A B 273 → False := by
  intro p deny
  have mem := (aux1117.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 85 273 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45478 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1117 → ¬ v t A B 48 → ¬ v t A B 103 → ¬ v t A B 130 → False := by
  intro p
  have hw := (aux1117.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 1 = Joint.decode 68 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 68 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [48, 103, 130] (by decide +kernel) hw

private theorem c45481 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1118 → ¬ v t A B 48 → ¬ v t A B 102 → ¬ v t A B 129 → False := by
  intro p
  have hw := (aux1118.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 2 = Joint.decode 66 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 66 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [48, 102, 129] (by decide +kernel) hw

private theorem c45482 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1119 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := (aux1119.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 60 248 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45483 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1119 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := (aux1119.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 39 227 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45484 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1119 → ¬ v t A B 48 → ¬ v t A B 49 → ¬ v t A B 50 → False := by
  intro p
  have hw := (aux1119.mp p).2.2
  rw [show insert (4 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 49 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 49 6 8)
    (fun q => Joint.decode 49 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 49).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [48, 49, 50] (by decide +kernel) hw

private theorem c45485 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 351 → False := by
  intro p; exact (aux1120.mp p).elim

private theorem c45486 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 273 → False := by
  intro p; exact (aux1120.mp p).elim

private theorem c45489 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 248 → False := by
  intro p; exact (aux1120.mp p).elim

private theorem c45490 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1120 → ¬ v t A B 227 → False := by
  intro p; exact (aux1120.mp p).elim

private theorem c45492 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 351 → False := by
  intro p deny
  have mem := ((aux1121.mp p).1 1 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 163 351 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45493 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 273 → False := by
  intro p deny
  have mem := ((aux1121.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 85 273 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45495 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := ((aux1121.mp p).1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45496 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := ((aux1121.mp p).1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 60 248 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45497 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := ((aux1121.mp p).1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 39 227 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45499 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1121 → ¬ v t A B 275 → False := by
  intro p deny
  exact deny ((litSingle (t := t) (A := A) (B := B) true 87 275 (by decide) rfl [0, 1, 2, 0, 3, 0, 4] rfl {0,3,5} (by unfold matchesSingle; decide +kernel)).mpr (aux1121.mp p).2.2.1)

private theorem c45501 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1115 → ¬ v t A B 1116 → ¬ v t A B 1117 → ¬ v t A B 1118 → ¬ v t A B 1119 → ¬ v t A B 1120 → ¬ v t A B 1121 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1115.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1116.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1117.mpr h2)
    · exact n2b (aux1118.mpr h2)
    · exact n2c (aux1119.mpr h2)
  · exact n3b (aux1121.mpr h3)

private theorem c45502 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1122 → ¬ v t A B 231 → False := by
  intro p deny
  have mem := (aux1122.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 43 231 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45503 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1122 → ¬ v t A B 273 → False := by
  intro p deny
  have mem := ((aux1122.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 85 273 (by decide) rfl [0, 1, 2, 0, 3, 0, 2] rfl {2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45505 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1122 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := ((aux1122.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45506 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1122 → ¬ v t A B 284 → False := by
  intro p deny
  have mem := ((aux1122.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 96 284 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {1,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45507 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1122 → ¬ v t A B 227 → False := by
  intro p deny
  have mem := ((aux1122.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 39 227 (by decide) rfl [0, 1, 1, 0, 2, 0, 3] rfl {1,2} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45509 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1122 → v t A B 228 → ¬ v t A B 275 → False := by
  intro p hd deny
  have htr : triple t B {1,2,6} (({0,3,5} : Finset V).erase 5) {4,5} := by
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
        show ({4,5} : Finset V) = {4,5} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 40 228 (by decide) rfl [0, 1, 1, 0, 2, 2, 1] rfl {1,2,6} {0,3} {4,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 87 275 (by decide) rfl [0, 1, 2, 0, 3, 0, 4] rfl {0,3,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1122.mp p).2.2 htr))

private theorem c45510 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 1114 → ¬ v t A B 1115 → ¬ v t A B 1122 → ¬ v t A B 249 → False := by
  intro p na1114 na1115 na1122 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 61 249 (by decide) rfl [0, 1, 1, 2, 3, 2, 1] rfl {1,2,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1115 (aux1115.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1114 (aux1114.mpr hand)
    · exact na1122 (aux1122.mpr hand)

private theorem c45511 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 1114 → ¬ v t A B 1115 → ¬ v t A B 1122 → ¬ v t A B 245 → False := by
  intro p na1114 na1115 na1122 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1115 (aux1115.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1114 (aux1114.mpr hand)
    · exact na1122 (aux1122.mpr hand)

private theorem c45512 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 225 → ¬ v t A B 1114 → ¬ v t A B 1115 → ¬ v t A B 1122 → ¬ v t A B 231 → False := by
  intro p na1114 na1115 na1122 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,3,5} 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 43 231 (by decide) rfl [0, 1, 1, 0, 2, 3, 1] rfl {1,2,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 4 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1115 (aux1115.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 4 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1114 (aux1114.mpr hand)
    · exact na1122 (aux1122.mpr hand)

private theorem c45513 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1123 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := (aux1123.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 129 130 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45514 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1123 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux1123.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45516 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1123 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux1123.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45517 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1123 → ¬ v t A B 164 → False := by
  intro p deny
  have mem := ((aux1123.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 163 164 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {0,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45518 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1123 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux1123.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45521 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1124 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := (aux1124.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45522 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1125 → ¬ v t A B 289 → False := by
  intro p deny
  have mem := aux1125.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = {1,3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45523 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1126 → ¬ v t A B 178 → False := by
  intro p deny
  have mem := (aux1126.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 177 178 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45524 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1126 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := (aux1126.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45525 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1126 → ¬ v t A B 191 → ¬ v t A B 289 → ¬ v t A B 307 → False := by
  intro p
  have hw := (aux1126.mp p).2.2
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 74 by decide,
      show ({0,4,5} : Finset V).erase 0 = Joint.decode 48 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 74 48 4)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [191, 289, 307] (by decide +kernel) hw

private theorem c45527 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1127 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := (aux1127.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45528 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1127 → ¬ v t A B 188 → ¬ v t A B 289 → ¬ v t A B 299 → False := by
  intro p
  have hw := (aux1127.mp p).2.2
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 74 by decide,
      show ({0,4,5} : Finset V).erase 4 = Joint.decode 33 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 74 33 4)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 289, 299] (by decide +kernel) hw

private theorem c45529 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1128 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := (aux1128.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45530 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1128 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := (aux1128.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45531 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1128 → ¬ v t A B 289 → ¬ v t A B 292 → ¬ v t A B 295 → False := by
  intro p
  have hw := (aux1128.mp p).2.2
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 74 by decide,
      show ({0,4,5} : Finset V).erase 5 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 74 17 4)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [289, 292, 295] (by decide +kernel) hw

private theorem c45532 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1129 → ¬ v t A B 178 → False := by
  intro p; exact (aux1129.mp p).elim

private theorem c45533 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1129 → ¬ v t A B 66 → False := by
  intro p; exact (aux1129.mp p).elim

private theorem c45536 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1129 → ¬ v t A B 141 → False := by
  intro p; exact (aux1129.mp p).elim

private theorem c45537 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1129 → ¬ v t A B 54 → False := by
  intro p; exact (aux1129.mp p).elim

private theorem c45539 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1130 → ¬ v t A B 178 → False := by
  intro p deny
  have mem := ((aux1130.mp p).1 0 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 177 178 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45540 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1130 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux1130.mp p).1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45543 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1130 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux1130.mp p).1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45544 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1130 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux1130.mp p).1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45548 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1124 → ¬ v t A B 1125 → ¬ v t A B 1126 → ¬ v t A B 1127 → ¬ v t A B 1128 → ¬ v t A B 1129 → ¬ v t A B 1130 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1124.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1125.mpr h1)
  · have hcases : ∀ d ∈ ({0,4,5} : Finset V), d = 0 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1126.mpr h2)
    · exact n2b (aux1127.mpr h2)
    · exact n2c (aux1128.mpr h2)
  · exact n3b (aux1130.mpr h3)

private theorem c45549 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1131 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := (aux1131.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 49 50 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45550 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1131 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := ((aux1131.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45552 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1131 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := ((aux1131.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45554 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1131 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := ((aux1131.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45557 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 1123 → ¬ v t A B 1124 → ¬ v t A B 1131 → ¬ v t A B 130 → False := by
  intro p na1123 na1124 na1131 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 129 130 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1124 (aux1124.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1123 (aux1123.mpr hand)
    · exact na1131 (aux1131.mpr hand)

private theorem c45558 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 1123 → ¬ v t A B 1124 → ¬ v t A B 1131 → ¬ v t A B 129 → False := by
  intro p na1123 na1124 na1131 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1124 (aux1124.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1123 (aux1123.mpr hand)
    · exact na1131 (aux1131.mpr hand)

private theorem c45559 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 1123 → ¬ v t A B 1124 → ¬ v t A B 1131 → ¬ v t A B 50 → False := by
  intro p na1123 na1124 na1131 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 49 50 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1124 (aux1124.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1123 (aux1123.mpr hand)
    · exact na1131 (aux1131.mpr hand)

private theorem c45560 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1132 → ¬ v t A B 317 → False := by
  intro p deny
  have mem := (aux1132.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 129 317 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45561 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1132 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := ((aux1132.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 65 253 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45563 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1132 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux1132.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45565 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1132 → ¬ v t A B 241 → False := by
  intro p deny
  have mem := ((aux1132.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 53 241 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45568 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 316 → False := by
  intro p deny
  have mem := (aux1133.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45569 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1134 → ¬ v t A B 102 → False := by
  intro p deny
  have mem := aux1134.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = {1,3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45570 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1135 → ¬ v t A B 365 → False := by
  intro p deny
  have mem := (aux1135.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 177 365 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45571 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1135 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := (aux1135.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 65 253 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45574 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1136 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := (aux1136.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45575 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1136 → ¬ v t A B 1 → ¬ v t A B 102 → ¬ v t A B 112 → False := by
  intro p
  have hw := (aux1136.mp p).2.2
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 74 by decide,
      show ({0,4,5} : Finset V).erase 4 = Joint.decode 33 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 74 33 4)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 102, 112] (by decide +kernel) hw

private theorem c45576 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1137 → ¬ v t A B 328 → False := by
  intro p deny
  have mem := (aux1137.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 328 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45578 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1137 → ¬ v t A B 102 → ¬ v t A B 105 → ¬ v t A B 108 → False := by
  intro p
  have hw := (aux1137.mp p).2.2
  rw [show insert (3 : V) (({1,2,6} : Finset V).erase 2) = Joint.decode 74 by decide,
      show ({0,4,5} : Finset V).erase 5 = Joint.decode 17 by decide,
      show ({2} : Finset V) = Joint.decode 4 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 74 17 4)
    (fun q => Joint.decode 74 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 74).Nonempty ∧ (s ∩ Joint.decode 4).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [102, 105, 108] (by decide +kernel) hw

private theorem c45579 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1138 → ¬ v t A B 365 → False := by
  intro p; exact (aux1138.mp p).elim

private theorem c45580 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1138 → ¬ v t A B 253 → False := by
  intro p; exact (aux1138.mp p).elim

private theorem c45582 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1138 → ¬ v t A B 245 → False := by
  intro p; exact (aux1138.mp p).elim

private theorem c45583 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1138 → ¬ v t A B 328 → False := by
  intro p; exact (aux1138.mp p).elim

private theorem c45586 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 365 → False := by
  intro p deny
  have mem := ((aux1139.mp p).1 0 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 177 365 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45587 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := ((aux1139.mp p).1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 65 253 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45589 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux1139.mp p).1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45590 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1139 → ¬ v t A B 328 → False := by
  intro p deny
  have mem := ((aux1139.mp p).1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 328 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45595 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1133 → ¬ v t A B 1134 → ¬ v t A B 1135 → ¬ v t A B 1136 → ¬ v t A B 1137 → ¬ v t A B 1138 → ¬ v t A B 1139 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1133.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1134.mpr h1)
  · have hcases : ∀ d ∈ ({0,4,5} : Finset V), d = 0 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1135.mpr h2)
    · exact n2b (aux1136.mpr h2)
    · exact n2c (aux1137.mpr h2)
  · exact n3b (aux1139.mpr h3)

private theorem c45596 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := (aux1140.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 49 237 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45597 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := ((aux1140.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 65 253 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45599 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := ((aux1140.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {0,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45600 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := ((aux1140.mp p).2.1 4 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 60 248 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {0,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45601 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → ¬ v t A B 241 → False := by
  intro p deny
  have mem := ((aux1140.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 53 241 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {0,4} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45603 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1140 → v t A B 236 → ¬ v t A B 257 → False := by
  intro p hd deny
  have htr : triple t B {0,4,5} (({1,2,6} : Finset V).erase 6) {3,6} := by
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
        show ({3,6} : Finset V) = {3,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 48 236 (by decide) rfl [0, 1, 1, 2, 0, 0, 2] rfl {0,4,5} {1,2} {3,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 69 257 (by decide) rfl [0, 1, 1, 2, 3, 4, 1] rfl {1,2,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1140.mp p).2.2 htr))

private theorem c45604 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 1132 → ¬ v t A B 1133 → ¬ v t A B 1140 → ¬ v t A B 317 → False := by
  intro p na1132 na1133 na1140 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 129 317 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {0,4,5} {2,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1133 (aux1133.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1132 (aux1132.mpr hand)
    · exact na1140 (aux1140.mpr hand)

private theorem c45605 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 1132 → ¬ v t A B 1133 → ¬ v t A B 1140 → ¬ v t A B 316 → False := by
  intro p na1132 na1133 na1140 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 2 (by decide)
    rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1133 (aux1133.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1132 (aux1132.mpr hand)
    · exact na1140 (aux1140.mpr hand)

private theorem c45606 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 1132 → ¬ v t A B 1133 → ¬ v t A B 1140 → ¬ v t A B 237 → False := by
  intro p na1132 na1133 na1140 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,2,6} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 49 237 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {0,4,5} {1,2} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({1,2,6} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 2 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1133 (aux1133.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,2,6} : Finset V), Census.bit 35617 3 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1132 (aux1132.mpr hand)
    · exact na1140 (aux1140.mpr hand)

private theorem c45607 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → ¬ v t A B 66 → False := by
  intro p deny
  have mem := (aux1141.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45608 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux1141.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 129 130 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45610 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux1141.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45611 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → ¬ v t A B 178 → False := by
  intro p deny
  have mem := ((aux1141.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 177 178 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {1,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45612 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux1141.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 49 50 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45614 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1141 → v t A B 41 → ¬ v t A B 132 → False := by
  intro p hd deny
  have htr : triple t A {1,2,6} (({0,4,5} : Finset V).erase 0) {3,0} := by
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
        show ({3,0} : Finset V) = {0,3} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 40 41 (by decide) rfl [0, 1, 1, 0, 2, 2, 1] rfl {1,2,6} {4,5} {0,3} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 131 132 (by decide) rfl [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1141.mp p).2.2 htr))

private theorem c45615 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1142 → ¬ v t A B 58 → False := by
  intro p deny
  have mem := (aux1142.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45616 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1143 → ¬ v t A B 225 → False := by
  intro p deny
  have mem := aux1143.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = {0,3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45617 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1144 → ¬ v t A B 164 → False := by
  intro p deny
  have mem := (aux1144.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 163 164 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45618 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1144 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := (aux1144.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 129 130 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45619 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1144 → ¬ v t A B 225 → ¬ v t A B 263 → ¬ v t A B 273 → False := by
  intro p
  have hw := (aux1144.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 1 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 41 68 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 263, 273] (by decide +kernel) hw

private theorem c45622 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1145 → ¬ v t A B 225 → ¬ v t A B 262 → ¬ v t A B 272 → False := by
  intro p
  have hw := (aux1145.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 2 = Joint.decode 66 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 41 66 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 262, 272] (by decide +kernel) hw

private theorem c45623 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1146 → ¬ v t A B 61 → False := by
  intro p deny
  have mem := (aux1146.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 60 61 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45624 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1146 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := (aux1146.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 49 50 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45625 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1146 → ¬ v t A B 225 → ¬ v t A B 226 → ¬ v t A B 227 → False := by
  intro p
  have hw := (aux1146.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 41 6 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 226, 227] (by decide +kernel) hw

private theorem c45627 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1147 → ¬ v t A B 130 → False := by
  intro p; exact (aux1147.mp p).elim

private theorem c45631 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1147 → ¬ v t A B 50 → False := by
  intro p; exact (aux1147.mp p).elim

private theorem c45634 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux1148.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 129 130 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45638 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1148 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux1148.mp p).1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 49 50 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45642 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1142 → ¬ v t A B 1143 → ¬ v t A B 1144 → ¬ v t A B 1145 → ¬ v t A B 1146 → ¬ v t A B 1147 → ¬ v t A B 1148 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1142.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1143.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1144.mpr h2)
    · exact n2b (aux1145.mpr h2)
    · exact n2c (aux1146.mpr h2)
  · exact n3b (aux1148.mpr h3)

private theorem c45643 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 54 → False := by
  intro p deny
  have mem := (aux1149.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45644 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 130 → False := by
  intro p deny
  have mem := ((aux1149.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 129 130 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45646 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux1149.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45647 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux1149.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {1,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45648 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → ¬ v t A B 50 → False := by
  intro p deny
  have mem := ((aux1149.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 49 50 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45650 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1149 → v t A B 51 → ¬ v t A B 132 → False := by
  intro p hd deny
  have htr : triple t A {1,2,6} (({0,4,5} : Finset V).erase 5) {3,5} := by
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
        show ({3,5} : Finset V) = {3,5} by decide]
    exact (litTriple (t := t) (A := A) (B := B) false 50 51 (by decide) rfl [0, 1, 1, 2, 0, 2, 1] rfl {1,2,6} {0,4} {3,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) false 131 132 (by decide) rfl [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1149.mp p).2.2 htr))

private theorem c45651 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 1141 → ¬ v t A B 1142 → ¬ v t A B 1149 → ¬ v t A B 66 → False := by
  intro p na1141 na1142 na1149 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 65 66 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1142 (aux1142.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1141 (aux1141.mpr hand)
    · exact na1149 (aux1149.mpr hand)

private theorem c45652 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 1141 → ¬ v t A B 1142 → ¬ v t A B 1149 → ¬ v t A B 58 → False := by
  intro p na1141 na1142 na1149 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 57 58 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1142 (aux1142.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1141 (aux1141.mpr hand)
    · exact na1149 (aux1149.mpr hand)

private theorem c45653 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 48 → ¬ v t A B 1141 → ¬ v t A B 1142 → ¬ v t A B 1149 → ¬ v t A B 54 → False := by
  intro p na1141 na1142 na1149 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 53 54 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1142 (aux1142.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1141 (aux1141.mpr hand)
    · exact na1149 (aux1149.mpr hand)

private theorem c45654 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 253 → False := by
  intro p deny
  have mem := (aux1150.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 65 253 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45655 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 317 → False := by
  intro p deny
  have mem := ((aux1150.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 129 317 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45657 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 316 → False := by
  intro p deny
  have mem := ((aux1150.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45658 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 365 → False := by
  intro p deny
  have mem := ((aux1150.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 177 365 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {1,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45659 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1150 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1150.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 49 237 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45662 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1151 → ¬ v t A B 245 → False := by
  intro p deny
  have mem := (aux1151.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45663 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1152 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := aux1152.mp p
  unfold endC1 at mem
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = {0,3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {1,2,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45664 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1153 → ¬ v t A B 351 → False := by
  intro p deny
  have mem := (aux1153.mp p).1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 163 351 (by decide) rfl [0, 1, 2, 3, 4, 0, 2] rfl {2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45665 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1153 → ¬ v t A B 317 → False := by
  intro p deny
  have mem := (aux1153.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 129 317 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45666 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1153 → ¬ v t A B 38 → ¬ v t A B 76 → ¬ v t A B 86 → False := by
  intro p
  have hw := (aux1153.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 1 = Joint.decode 68 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 68 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 68 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 76, 86] (by decide +kernel) hw

private theorem c45667 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1154 → ¬ v t A B 350 → False := by
  intro p deny
  have mem := (aux1154.mp p).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 162 350 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45669 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1154 → ¬ v t A B 38 → ¬ v t A B 75 → ¬ v t A B 85 → False := by
  intro p
  have hw := (aux1154.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 2 = Joint.decode 66 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 66 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 75, 85] (by decide +kernel) hw

private theorem c45670 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1155 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := (aux1155.mp p).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 60 248 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45671 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1155 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := (aux1155.mp p).2.1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 49 237 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45672 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1155 → ¬ v t A B 38 → ¬ v t A B 39 → ¬ v t A B 40 → False := by
  intro p
  have hw := (aux1155.mp p).2.2
  rw [show insert (3 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 41 by decide,
      show ({1,2,6} : Finset V).erase 6 = Joint.decode 6 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 41 6 16)
    (fun q => Joint.decode 41 ∈ q ∧ (∃ s ∈ q, Joint.decode 6 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 41).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 39, 40] (by decide +kernel) hw

private theorem c45674 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1156 → ¬ v t A B 317 → False := by
  intro p; exact (aux1156.mp p).elim

private theorem c45675 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1156 → ¬ v t A B 350 → False := by
  intro p; exact (aux1156.mp p).elim

private theorem c45677 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1156 → ¬ v t A B 248 → False := by
  intro p; exact (aux1156.mp p).elim

private theorem c45678 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1156 → ¬ v t A B 237 → False := by
  intro p; exact (aux1156.mp p).elim

private theorem c45681 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 317 → False := by
  intro p deny
  have mem := ((aux1157.mp p).1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 129 317 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45682 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 350 → False := by
  intro p deny
  have mem := ((aux1157.mp p).1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 162 350 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45684 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 248 → False := by
  intro p deny
  have mem := ((aux1157.mp p).1 6 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 60 248 (by decide) rfl [0, 1, 1, 2, 3, 0, 4] rfl {1,2} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45685 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1157 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1157.mp p).1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 49 237 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45689 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1151 → ¬ v t A B 1152 → ¬ v t A B 1153 → ¬ v t A B 1154 → ¬ v t A B 1155 → ¬ v t A B 1156 → ¬ v t A B 1157 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1151.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1152.mpr h1)
  · have hcases : ∀ d ∈ ({1,2,6} : Finset V), d = 1 ∨ d = 2 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1153.mpr h2)
    · exact n2b (aux1154.mpr h2)
    · exact n2c (aux1155.mpr h2)
  · exact n3b (aux1157.mpr h3)

private theorem c45690 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 241 → False := by
  intro p deny
  have mem := (aux1158.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 53 241 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45691 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 317 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 1 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 1 = {2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 129 317 (by decide) rfl [0, 1, 2, 3, 0, 0, 2] rfl {2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45693 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 316 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 2 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45694 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 328 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 2 (by decide)).1
  rw [show ({1,2,6} : Finset V).erase 2 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 328 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {1,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45695 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → ¬ v t A B 237 → False := by
  intro p deny
  have mem := ((aux1158.mp p).2.1 6 (by decide)).2
  rw [show ({1,2,6} : Finset V).erase 6 = {1,2} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 49 237 (by decide) rfl [0, 1, 1, 2, 0, 0, 3] rfl {1,2} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45697 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1158 → v t A B 238 → ¬ v t A B 319 → False := by
  intro p hd deny
  have htr : triple t B {1,2,6} (({0,4,5} : Finset V).erase 5) {3,5} := by
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
        show ({3,5} : Finset V) = {3,5} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 50 238 (by decide) rfl [0, 1, 1, 2, 0, 2, 1] rfl {1,2,6} {0,4} {3,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 131 319 (by decide) rfl [0, 1, 2, 3, 0, 0, 4] rfl {0,4,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1158.mp p).2.2 htr))

private theorem c45698 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 1150 → ¬ v t A B 1151 → ¬ v t A B 1158 → ¬ v t A B 253 → False := by
  intro p na1150 na1151 na1158 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 65 253 (by decide) rfl [0, 1, 1, 2, 3, 3, 1] rfl {1,2,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1151 (aux1151.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1150 (aux1150.mpr hand)
    · exact na1158 (aux1158.mpr hand)

private theorem c45699 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 1150 → ¬ v t A B 1151 → ¬ v t A B 1158 → ¬ v t A B 245 → False := by
  intro p na1150 na1151 na1158 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 57 245 (by decide) rfl [0, 1, 1, 2, 3, 0, 1] rfl {1,2,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1151 (aux1151.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1150 (aux1150.mpr hand)
    · exact na1158 (aux1158.mpr hand)

private theorem c45700 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 235 → ¬ v t A B 1150 → ¬ v t A B 1151 → ¬ v t A B 1158 → ¬ v t A B 241 → False := by
  intro p na1150 na1151 na1158 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,2,6} {0,4,5} 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {1,2,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 53 241 (by decide) rfl [0, 1, 1, 2, 0, 3, 1] rfl {1,2,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 3 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1151 (aux1151.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 3 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1150 (aux1150.mpr hand)
    · exact na1158 (aux1158.mpr hand)

private theorem c45701 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1159 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := (aux1159.mp p).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {0,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45702 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1159 → ¬ v t A B 154 → False := by
  intro p deny
  have mem := ((aux1159.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 153 154 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45706 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1159 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux1159.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {0,3} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45709 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1160 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := (aux1160.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45710 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1161 → ¬ v t A B 225 → False := by
  intro p deny
  have mem := aux1161.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = {1,2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 37 225 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45711 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1162 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := (aux1162.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 172 173 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45712 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1162 → ¬ v t A B 154 → False := by
  intro p deny
  have mem := (aux1162.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 153 154 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45713 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1162 → ¬ v t A B 225 → ¬ v t A B 238 → ¬ v t A B 249 → False := by
  intro p
  have hw := (aux1162.mp p).2.2
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 70 by decide,
      show ({0,3,5} : Finset V).erase 0 = Joint.decode 40 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 70 40 16)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 40 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 238, 249] (by decide +kernel) hw

private theorem c45716 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1163 → ¬ v t A B 225 → ¬ v t A B 235 → ¬ v t A B 245 → False := by
  intro p
  have hw := (aux1163.mp p).2.2
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 70 by decide,
      show ({0,3,5} : Finset V).erase 3 = Joint.decode 33 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 70 33 16)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 235, 245] (by decide +kernel) hw

private theorem c45717 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1164 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := (aux1164.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 96 97 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {0,3} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45718 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1164 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := (aux1164.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {0,3} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45719 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1164 → ¬ v t A B 225 → ¬ v t A B 228 → ¬ v t A B 231 → False := by
  intro p
  have hw := (aux1164.mp p).2.2
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 70 by decide,
      show ({0,3,5} : Finset V).erase 5 = Joint.decode 9 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 70 9 16)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 228, 231] (by decide +kernel) hw

private theorem c45720 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1165 → ¬ v t A B 173 → False := by
  intro p; exact (aux1165.mp p).elim

private theorem c45721 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1165 → ¬ v t A B 154 → False := by
  intro p; exact (aux1165.mp p).elim

private theorem c45724 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1165 → ¬ v t A B 97 → False := by
  intro p; exact (aux1165.mp p).elim

private theorem c45725 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1165 → ¬ v t A B 81 → False := by
  intro p; exact (aux1165.mp p).elim

private theorem c45727 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux1166.mp p).1 0 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 172 173 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45728 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 154 → False := by
  intro p deny
  have mem := ((aux1166.mp p).1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 153 154 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45731 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := ((aux1166.mp p).1 5 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 96 97 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {0,3} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45732 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1166 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux1166.mp p).1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {0,3} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45736 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1160 → ¬ v t A B 1161 → ¬ v t A B 1162 → ¬ v t A B 1163 → ¬ v t A B 1164 → ¬ v t A B 1165 → ¬ v t A B 1166 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1160.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1161.mpr h1)
  · have hcases : ∀ d ∈ ({0,3,5} : Finset V), d = 0 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1162.mpr h2)
    · exact n2b (aux1163.mpr h2)
    · exact n2c (aux1164.mpr h2)
  · exact n3b (aux1166.mpr h3)

private theorem c45737 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := (aux1167.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {0,3,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45738 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 154 → False := by
  intro p deny
  have mem := ((aux1167.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 153 154 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45742 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1167 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := ((aux1167.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {0,3} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45745 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 1159 → ¬ v t A B 1160 → ¬ v t A B 1167 → ¬ v t A B 87 → False := by
  intro p na1159 na1160 na1167 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,4,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {0,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1160 (aux1160.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1159 (aux1159.mpr hand)
    · exact na1167 (aux1167.mpr hand)

private theorem c45746 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 1159 → ¬ v t A B 1160 → ¬ v t A B 1167 → ¬ v t A B 85 → False := by
  intro p na1159 na1160 na1167 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,4,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1160 (aux1160.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1159 (aux1159.mpr hand)
    · exact na1167 (aux1167.mpr hand)

private theorem c45747 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 1159 → ¬ v t A B 1160 → ¬ v t A B 1167 → ¬ v t A B 77 → False := by
  intro p na1159 na1160 na1167 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,3,5} {1,4,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {0,3,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1160 (aux1160.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1159 (aux1159.mpr hand)
    · exact na1167 (aux1167.mpr hand)

private theorem c45748 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 274 → False := by
  intro p deny
  have mem := (aux1168.mp p).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 86 274 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {0,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45749 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 341 → False := by
  intro p deny
  have mem := ((aux1168.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 153 341 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45751 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := ((aux1168.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45753 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → ¬ v t A B 268 → False := by
  intro p deny
  have mem := ((aux1168.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 80 268 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {0,3} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45755 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1168 → v t A B 226 → ¬ v t A B 345 → False := by
  intro p hd deny
  have htr : triple t B {0,3,5} (({1,4,6} : Finset V).erase 1) {2,1} := by
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
        show ({2,1} : Finset V) = {1,2} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 38 226 (by decide) rfl [0, 1, 1, 0, 2, 0, 2] rfl {0,3,5} {4,6} {1,2} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 157 345 (by decide) rfl [0, 1, 2, 3, 1, 4, 1] rfl {1,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1168.mp p).2.2 htr))

private theorem c45756 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1169 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := (aux1169.mp p).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45757 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1170 → ¬ v t A B 38 → False := by
  intro p deny
  have mem := aux1170.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = {1,2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 37 38 (by decide) rfl [0, 1, 1, 0, 2, 0, 1] rfl {0,3,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45758 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1171 → ¬ v t A B 360 → False := by
  intro p deny
  have mem := (aux1171.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 172 360 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45759 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1171 → ¬ v t A B 341 → False := by
  intro p deny
  have mem := (aux1171.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 153 341 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45762 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1172 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := (aux1172.mp p).2.1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45763 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1172 → ¬ v t A B 38 → ¬ v t A B 48 → ¬ v t A B 58 → False := by
  intro p
  have hw := (aux1172.mp p).2.2
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 70 by decide,
      show ({0,3,5} : Finset V).erase 3 = Joint.decode 33 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 70 33 16)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 48, 58] (by decide +kernel) hw

private theorem c45764 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1173 → ¬ v t A B 284 → False := by
  intro p deny
  have mem := (aux1173.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 96 284 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {0,3} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45766 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1173 → ¬ v t A B 38 → ¬ v t A B 41 → ¬ v t A B 44 → False := by
  intro p
  have hw := (aux1173.mp p).2.2
  rw [show insert (2 : V) (({1,4,6} : Finset V).erase 4) = Joint.decode 70 by decide,
      show ({0,3,5} : Finset V).erase 5 = Joint.decode 9 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 70 9 16)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 9 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 41, 44] (by decide +kernel) hw

private theorem c45768 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1174 → ¬ v t A B 341 → False := by
  intro p; exact (aux1174.mp p).elim

private theorem c45770 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1174 → ¬ v t A B 333 → False := by
  intro p; exact (aux1174.mp p).elim

private theorem c45771 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1174 → ¬ v t A B 284 → False := by
  intro p; exact (aux1174.mp p).elim

private theorem c45775 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1175 → ¬ v t A B 341 → False := by
  intro p deny
  have mem := ((aux1175.mp p).1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 153 341 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45777 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1175 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := ((aux1175.mp p).1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45778 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1175 → ¬ v t A B 284 → False := by
  intro p deny
  have mem := ((aux1175.mp p).1 5 (by decide)).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
      show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 96 284 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {0,3} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45783 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1169 → ¬ v t A B 1170 → ¬ v t A B 1171 → ¬ v t A B 1172 → ¬ v t A B 1173 → ¬ v t A B 1174 → ¬ v t A B 1175 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1169.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1170.mpr h1)
  · have hcases : ∀ d ∈ ({0,3,5} : Finset V), d = 0 ∨ d = 3 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1171.mpr h2)
    · exact n2b (aux1172.mpr h2)
    · exact n2c (aux1173.mpr h2)
  · exact n3b (aux1175.mpr h3)

private theorem c45784 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 264 → False := by
  intro p deny
  have mem := (aux1176.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 264 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {0,3,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45785 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 341 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 0 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 153 341 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45787 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 3 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {0,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45789 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → ¬ v t A B 268 → False := by
  intro p deny
  have mem := ((aux1176.mp p).2.1 5 (by decide)).2
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 80 268 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {0,3} {1,4,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45791 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1176 → v t A B 263 → ¬ v t A B 345 → False := by
  intro p hd deny
  have htr : triple t B {0,3,5} (({1,4,6} : Finset V).erase 6) {2,6} := by
    rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
        show ({2,6} : Finset V) = {2,6} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 75 263 (by decide) rfl [0, 1, 2, 0, 1, 0, 2] rfl {0,3,5} {1,4} {2,6} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 157 345 (by decide) rfl [0, 1, 2, 3, 1, 4, 1] rfl {1,4,6} (by unfold matchesSingle; decide +kernel)).mpr ((aux1176.mp p).2.2 htr))

private theorem c45792 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 1168 → ¬ v t A B 1169 → ¬ v t A B 1176 → ¬ v t A B 274 → False := by
  intro p na1168 na1169 na1176 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,4,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 86 274 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {0,3,5} {4,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1169 (aux1169.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1168 (aux1168.mpr hand)
    · exact na1176 (aux1176.mpr hand)

private theorem c45793 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 1168 → ¬ v t A B 1169 → ¬ v t A B 1176 → ¬ v t A B 272 → False := by
  intro p na1168 na1169 na1176 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,4,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {0,3,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1169 (aux1169.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1168 (aux1168.mpr hand)
    · exact na1176 (aux1176.mpr hand)

private theorem c45794 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 1168 → ¬ v t A B 1169 → ¬ v t A B 1176 → ¬ v t A B 264 → False := by
  intro p na1168 na1169 na1176 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,3,5} {1,4,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {0,3,5} {1,4,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 76 264 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {0,3,5} {1,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,4,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1169 (aux1169.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,4,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1168 (aux1168.mpr hand)
    · exact na1176 (aux1176.mpr hand)

private theorem c45795 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 154 → False := by
  intro p deny
  have mem := (aux1177.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 153 154 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {1,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45796 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45798 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45799 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 173 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 172 173 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {1,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45800 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1177 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux1177.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45803 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1178 → ¬ v t A B 146 → False := by
  intro p deny
  have mem := (aux1178.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45804 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1179 → ¬ v t A B 198 → False := by
  intro p deny
  have mem := aux1179.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = {0,2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 10 198 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45805 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1180 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := (aux1180.mp p).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 165 166 (by decide) rfl [0, 1, 2, 3, 4, 0, 4] rfl {4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45806 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1180 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := (aux1180.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45807 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1180 → ¬ v t A B 189 → ¬ v t A B 198 → ¬ v t A B 210 → False := by
  intro p
  have hw := (aux1180.mp p).2.2
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 37 by decide,
      show ({1,4,6} : Finset V).erase 1 = Joint.decode 80 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 37 80 8)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [189, 198, 210] (by decide +kernel) hw

private theorem c45810 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1181 → ¬ v t A B 188 → ¬ v t A B 198 → ¬ v t A B 208 → False := by
  intro p
  have hw := (aux1181.mp p).2.2
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 37 by decide,
      show ({1,4,6} : Finset V).erase 4 = Joint.decode 66 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 37 66 8)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 198, 208] (by decide +kernel) hw

private theorem c45811 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1182 → ¬ v t A B 149 → False := by
  intro p deny
  have mem := (aux1182.mp p).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 148 149 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {1,4} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45812 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1182 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := (aux1182.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45813 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1182 → ¬ v t A B 198 → ¬ v t A B 199 → ¬ v t A B 200 → False := by
  intro p
  have hw := (aux1182.mp p).2.2
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 37 by decide,
      show ({1,4,6} : Finset V).erase 6 = Joint.decode 18 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 37 18 8)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 18 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [198, 199, 200] (by decide +kernel) hw

private theorem c45814 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1183 → ¬ v t A B 166 → False := by
  intro p; exact (aux1183.mp p).elim

private theorem c45815 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1183 → ¬ v t A B 87 → False := by
  intro p; exact (aux1183.mp p).elim

private theorem c45818 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1183 → ¬ v t A B 149 → False := by
  intro p; exact (aux1183.mp p).elim

private theorem c45819 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1183 → ¬ v t A B 77 → False := by
  intro p; exact (aux1183.mp p).elim

private theorem c45821 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 166 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 1 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 165 166 (by decide) rfl [0, 1, 2, 3, 4, 0, 4] rfl {4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45822 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45825 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 149 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 6 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide,
      show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 148 149 (by decide) rfl [0, 1, 2, 3, 1, 0, 4] rfl {1,4} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45826 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1184 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux1184.mp p).1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45830 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1178 → ¬ v t A B 1179 → ¬ v t A B 1180 → ¬ v t A B 1181 → ¬ v t A B 1182 → ¬ v t A B 1183 → ¬ v t A B 1184 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1178.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1179.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,6} : Finset V), d = 1 ∨ d = 4 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1180.mpr h2)
    · exact n2b (aux1181.mpr h2)
    · exact n2c (aux1182.mpr h2)
  · exact n3b (aux1184.mpr h3)

private theorem c45831 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1185 → ¬ v t A B 81 → False := by
  intro p deny
  have mem := (aux1185.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45832 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1185 → ¬ v t A B 87 → False := by
  intro p deny
  have mem := ((aux1185.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 86 87 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45834 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1185 → ¬ v t A B 85 → False := by
  intro p deny
  have mem := ((aux1185.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 84 85 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45835 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1185 → ¬ v t A B 97 → False := by
  intro p deny
  have mem := ((aux1185.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 96 97 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {1,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45836 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1185 → ¬ v t A B 77 → False := by
  intro p deny
  have mem := ((aux1185.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 76 77 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45839 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 1177 → ¬ v t A B 1178 → ¬ v t A B 1185 → ¬ v t A B 154 → False := by
  intro p na1177 na1178 na1185 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 153 154 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {1,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1178 (aux1178.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1177 (aux1177.mpr hand)
    · exact na1185 (aux1185.mpr hand)

private theorem c45840 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 1177 → ¬ v t A B 1178 → ¬ v t A B 1185 → ¬ v t A B 146 → False := by
  intro p na1177 na1178 na1185 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 145 146 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1178 (aux1178.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1177 (aux1177.mpr hand)
    · exact na1185 (aux1185.mpr hand)

private theorem c45841 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 75 → ¬ v t A B 1177 → ¬ v t A B 1178 → ¬ v t A B 1185 → ¬ v t A B 81 → False := by
  intro p na1177 na1178 na1185 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 74 75 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 80 81 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1178 (aux1178.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1177 (aux1177.mpr hand)
    · exact na1185 (aux1185.mpr hand)

private theorem c45842 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1186 → ¬ v t A B 341 → False := by
  intro p deny
  have mem := (aux1186.mp p).1
  rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 153 341 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {1,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45843 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1186 → ¬ v t A B 274 → False := by
  intro p deny
  have mem := ((aux1186.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 86 274 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45846 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1186 → ¬ v t A B 360 → False := by
  intro p deny
  have mem := ((aux1186.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 172 360 (by decide) rfl [0, 1, 2, 3, 4, 3, 1] rfl {1,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45847 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1186 → ¬ v t A B 264 → False := by
  intro p deny
  have mem := ((aux1186.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 264 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45850 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1187 → ¬ v t A B 333 → False := by
  intro p deny
  have mem := (aux1187.mp p).1
  rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45851 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1188 → ¬ v t A B 11 → False := by
  intro p deny
  have mem := aux1188.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = {0,2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 10 11 (by decide) rfl [0, 1, 0, 2, 1, 0, 1] rfl {1,4,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45853 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1189 → ¬ v t A B 274 → False := by
  intro p deny
  have mem := (aux1189.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 86 274 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45854 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1189 → ¬ v t A B 2 → ¬ v t A B 11 → ¬ v t A B 23 → False := by
  intro p
  have hw := (aux1189.mp p).2.2
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 37 by decide,
      show ({1,4,6} : Finset V).erase 1 = Joint.decode 80 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 37 80 8)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 80 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [2, 11, 23] (by decide +kernel) hw

private theorem c45856 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1190 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := (aux1190.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45857 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1190 → ¬ v t A B 1 → ¬ v t A B 11 → ¬ v t A B 21 → False := by
  intro p
  have hw := (aux1190.mp p).2.2
  rw [show insert (2 : V) (({0,3,5} : Finset V).erase 3) = Joint.decode 37 by decide,
      show ({1,4,6} : Finset V).erase 4 = Joint.decode 66 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 37 66 8)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 11, 21] (by decide +kernel) hw

private theorem c45859 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1191 → ¬ v t A B 264 → False := by
  intro p deny
  have mem := (aux1191.mp p).2.1
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 264 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45866 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1192 → ¬ v t A B 264 → False := by
  intro p; exact (aux1192.mp p).elim

private theorem c45873 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1193 → ¬ v t A B 264 → False := by
  intro p deny
  have mem := ((aux1193.mp p).1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 264 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45877 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1187 → ¬ v t A B 1188 → ¬ v t A B 1189 → ¬ v t A B 1190 → ¬ v t A B 1191 → ¬ v t A B 1192 → ¬ v t A B 1193 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1187.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1188.mpr h1)
  · have hcases : ∀ d ∈ ({1,4,6} : Finset V), d = 1 ∨ d = 4 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1189.mpr h2)
    · exact n2b (aux1190.mpr h2)
    · exact n2c (aux1191.mpr h2)
  · exact n3b (aux1193.mpr h3)

private theorem c45878 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1194 → ¬ v t A B 268 → False := by
  intro p deny
  have mem := (aux1194.mp p).1
  rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 80 268 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45879 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1194 → ¬ v t A B 274 → False := by
  intro p deny
  have mem := ((aux1194.mp p).2.1 1 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 1 = {4,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 86 274 (by decide) rfl [0, 1, 2, 0, 3, 0, 3] rfl {4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45881 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1194 → ¬ v t A B 272 → False := by
  intro p deny
  have mem := ((aux1194.mp p).2.1 4 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 84 272 (by decide) rfl [0, 1, 2, 0, 3, 0, 1] rfl {1,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45882 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1194 → ¬ v t A B 284 → False := by
  intro p deny
  have mem := ((aux1194.mp p).2.1 4 (by decide)).1
  rw [show ({1,4,6} : Finset V).erase 4 = {1,6} by decide,
      show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 96 284 (by decide) rfl [0, 1, 2, 0, 3, 4, 1] rfl {1,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45883 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1194 → ¬ v t A B 264 → False := by
  intro p deny
  have mem := ((aux1194.mp p).2.1 6 (by decide)).2
  rw [show ({1,4,6} : Finset V).erase 6 = {1,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 76 264 (by decide) rfl [0, 1, 2, 0, 1, 0, 3] rfl {1,4} {0,3,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45885 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1194 → v t A B 265 → ¬ v t A B 275 → False := by
  intro p hd deny
  have htr : triple t B {1,4,6} (({0,3,5} : Finset V).erase 5) {2,5} := by
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide,
        show ({2,5} : Finset V) = {2,5} by decide]
    exact (litTriple (t := t) (A := A) (B := B) true 77 265 (by decide) rfl [0, 1, 2, 0, 1, 2, 1] rfl {1,4,6} {0,3} {2,5} (by unfold matchesTriple; decide +kernel)).mp hd
  exact deny ((litSingle (t := t) (A := A) (B := B) true 87 275 (by decide) rfl [0, 1, 2, 0, 3, 0, 4] rfl {0,3,5} (by unfold matchesSingle; decide +kernel)).mpr ((aux1194.mp p).2.2 htr))

private theorem c45886 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 1186 → ¬ v t A B 1187 → ¬ v t A B 1194 → ¬ v t A B 341 → False := by
  intro p na1186 na1187 na1194 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,3,5} : Finset V).erase 0 = {3,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 153 341 (by decide) rfl [0, 1, 2, 3, 1, 3, 1] rfl {1,4,6} {3,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1187 (aux1187.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1186 (aux1186.mpr hand)
    · exact na1194 (aux1194.mpr hand)

private theorem c45887 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 1186 → ¬ v t A B 1187 → ¬ v t A B 1194 → ¬ v t A B 333 → False := by
  intro p na1186 na1187 na1194 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({0,3,5} : Finset V).erase 3 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 145 333 (by decide) rfl [0, 1, 2, 3, 1, 0, 1] rfl {1,4,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1187 (aux1187.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1186 (aux1186.mpr hand)
    · exact na1194 (aux1194.mpr hand)

private theorem c45888 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 262 → ¬ v t A B 1186 → ¬ v t A B 1187 → ¬ v t A B 1194 → ¬ v t A B 268 → False := by
  intro p na1186 na1187 na1194 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,4,6} {0,3,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 74 262 (by decide) rfl [0, 1, 2, 0, 1, 0, 1] rfl {1,4,6} {0,3,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,3,5} : Finset V).erase 5 = {0,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 80 268 (by decide) rfl [0, 1, 2, 0, 1, 3, 1] rfl {1,4,6} {0,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,3,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1187 (aux1187.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,3,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1186 (aux1186.mpr hand)
    · exact na1194 (aux1194.mpr hand)

private theorem c45889 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1195 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := (aux1195.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 130 131 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45890 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1195 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux1195.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 119 120 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45892 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1195 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux1195.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45894 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1195 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux1195.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 107 108 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45897 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1196 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := (aux1196.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45898 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1197 → ¬ v t A B 235 → False := by
  intro p deny
  have mem := aux1197.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = {1,2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 47 235 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45899 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1198 → ¬ v t A B 178 → False := by
  intro p deny
  have mem := (aux1198.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 177 178 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45900 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1198 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := (aux1198.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 119 120 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45901 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1198 → ¬ v t A B 228 → ¬ v t A B 235 → ¬ v t A B 253 → False := by
  intro p
  have hw := (aux1198.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 0 = Joint.decode 48 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 70 48 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [228, 235, 253] (by decide +kernel) hw

private theorem c45902 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1199 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux1199.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {0,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45904 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1199 → ¬ v t A B 225 → ¬ v t A B 235 → ¬ v t A B 245 → False := by
  intro p
  have hw := (aux1199.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 4 = Joint.decode 33 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 70 33 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [225, 235, 245] (by decide +kernel) hw

private theorem c45905 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1200 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := (aux1200.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45906 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1200 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := (aux1200.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 107 108 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45907 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1200 → ¬ v t A B 235 → ¬ v t A B 238 → ¬ v t A B 241 → False := by
  intro p
  have hw := (aux1200.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 5 = Joint.decode 17 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 70 17 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [235, 238, 241] (by decide +kernel) hw

private theorem c45909 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1201 → ¬ v t A B 120 → False := by
  intro p; exact (aux1201.mp p).elim

private theorem c45913 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1201 → ¬ v t A B 108 → False := by
  intro p; exact (aux1201.mp p).elim

private theorem c45916 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1202 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux1202.mp p).1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 119 120 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45920 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1202 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux1202.mp p).1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 107 108 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45924 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1196 → ¬ v t A B 1197 → ¬ v t A B 1198 → ¬ v t A B 1199 → ¬ v t A B 1200 → ¬ v t A B 1201 → ¬ v t A B 1202 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1196.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1197.mpr h1)
  · have hcases : ∀ d ∈ ({0,4,5} : Finset V), d = 0 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1198.mpr h2)
    · exact n2b (aux1199.mpr h2)
    · exact n2c (aux1200.mpr h2)
  · exact n3b (aux1202.mpr h3)

private theorem c45925 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1203 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux1203.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 103 104 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45926 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1203 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := ((aux1203.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 119 120 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45928 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1203 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := ((aux1203.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45930 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1203 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := ((aux1203.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 107 108 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45933 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 1195 → ¬ v t A B 1196 → ¬ v t A B 1203 → ¬ v t A B 131 → False := by
  intro p na1195 na1196 na1203 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 130 131 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1196 (aux1196.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1195 (aux1195.mpr hand)
    · exact na1203 (aux1203.mpr hand)

private theorem c45934 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 1195 → ¬ v t A B 1196 → ¬ v t A B 1203 → ¬ v t A B 129 → False := by
  intro p na1195 na1196 na1203 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1196 (aux1196.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1195 (aux1195.mpr hand)
    · exact na1203 (aux1203.mpr hand)

private theorem c45935 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 1195 → ¬ v t A B 1196 → ¬ v t A B 1203 → ¬ v t A B 104 → False := by
  intro p na1195 na1196 na1203 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 103 104 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1196 (aux1196.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1195 (aux1195.mpr hand)
    · exact na1203 (aux1203.mpr hand)

private theorem c45936 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1204 → ¬ v t A B 318 → False := by
  intro p deny
  have mem := (aux1204.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 130 318 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45937 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1204 → ¬ v t A B 307 → False := by
  intro p deny
  have mem := ((aux1204.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 119 307 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45939 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1204 → ¬ v t A B 299 → False := by
  intro p deny
  have mem := ((aux1204.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45941 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1204 → ¬ v t A B 295 → False := by
  intro p deny
  have mem := ((aux1204.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 107 295 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45944 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1205 → ¬ v t A B 316 → False := by
  intro p deny
  have mem := (aux1205.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45945 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1206 → ¬ v t A B 48 → False := by
  intro p deny
  have mem := aux1206.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = {1,2,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 47 48 (by decide) rfl [0, 1, 1, 2, 0, 0, 1] rfl {0,4,5} {1,2,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45946 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1207 → ¬ v t A B 365 → False := by
  intro p deny
  have mem := (aux1207.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 177 365 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45947 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1207 → ¬ v t A B 307 → False := by
  intro p deny
  have mem := (aux1207.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 119 307 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45948 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1207 → ¬ v t A B 41 → ¬ v t A B 48 → ¬ v t A B 66 → False := by
  intro p
  have hw := (aux1207.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 0 = Joint.decode 48 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 70 48 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 48 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [41, 48, 66] (by decide +kernel) hw

private theorem c45951 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1208 → ¬ v t A B 38 → ¬ v t A B 48 → ¬ v t A B 58 → False := by
  intro p
  have hw := (aux1208.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 4 = Joint.decode 33 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 70 33 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 33 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [38, 48, 58] (by decide +kernel) hw

private theorem c45952 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1209 → ¬ v t A B 328 → False := by
  intro p deny
  have mem := (aux1209.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 328 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45953 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1209 → ¬ v t A B 295 → False := by
  intro p deny
  have mem := (aux1209.mp p).2.1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 107 295 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45954 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1209 → ¬ v t A B 48 → ¬ v t A B 51 → ¬ v t A B 54 → False := by
  intro p
  have hw := (aux1209.mp p).2.2
  rw [show insert (2 : V) (({1,3,6} : Finset V).erase 3) = Joint.decode 70 by decide,
      show ({0,4,5} : Finset V).erase 5 = Joint.decode 17 by decide,
      show ({3} : Finset V) = Joint.decode 8 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 70 17 8)
    (fun q => Joint.decode 70 ∈ q ∧ (∃ s ∈ q, Joint.decode 17 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 70).Nonempty ∧ (s ∩ Joint.decode 8).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [48, 51, 54] (by decide +kernel) hw

private theorem c45956 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1210 → ¬ v t A B 307 → False := by
  intro p; exact (aux1210.mp p).elim

private theorem c45959 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1210 → ¬ v t A B 328 → False := by
  intro p; exact (aux1210.mp p).elim

private theorem c45960 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1210 → ¬ v t A B 295 → False := by
  intro p; exact (aux1210.mp p).elim

private theorem c45963 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1211 → ¬ v t A B 307 → False := by
  intro p deny
  have mem := ((aux1211.mp p).1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 119 307 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45966 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1211 → ¬ v t A B 328 → False := by
  intro p deny
  have mem := ((aux1211.mp p).1 5 (by decide)).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide,
      show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 140 328 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {0,4} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45967 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1211 → ¬ v t A B 295 → False := by
  intro p deny
  have mem := ((aux1211.mp p).1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 107 295 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45971 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1205 → ¬ v t A B 1206 → ¬ v t A B 1207 → ¬ v t A B 1208 → ¬ v t A B 1209 → ¬ v t A B 1210 → ¬ v t A B 1211 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1205.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1206.mpr h1)
  · have hcases : ∀ d ∈ ({0,4,5} : Finset V), d = 0 ∨ d = 4 ∨ d = 5 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1207.mpr h2)
    · exact n2b (aux1208.mpr h2)
    · exact n2c (aux1209.mpr h2)
  · exact n3b (aux1211.mpr h3)

private theorem c45973 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1212 → ¬ v t A B 307 → False := by
  intro p deny
  have mem := ((aux1212.mp p).2.1 0 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 119 307 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45975 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1212 → ¬ v t A B 299 → False := by
  intro p deny
  have mem := ((aux1212.mp p).2.1 4 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {0,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45977 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1212 → ¬ v t A B 295 → False := by
  intro p deny
  have mem := ((aux1212.mp p).2.1 5 (by decide)).2
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 107 295 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {0,4} {1,3,6} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45980 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 1204 → ¬ v t A B 1205 → ¬ v t A B 1212 → ¬ v t A B 318 → False := by
  intro p na1204 na1205 na1212 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 1 (by decide)
    rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 130 318 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {0,4,5} {3,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1205 (aux1205.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1204 (aux1204.mpr hand)
    · exact na1212 (aux1212.mpr hand)

private theorem c45981 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 1204 → ¬ v t A B 1205 → ¬ v t A B 1212 → ¬ v t A B 316 → False := by
  intro p na1204 na1205 na1212 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 3 (by decide)
    rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {0,4,5} {1,6} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1205 (aux1205.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1204 (aux1204.mpr hand)
    · exact na1212 (aux1212.mpr hand)

private theorem c45982 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 1204 → ¬ v t A B 1205 → ¬ v t A B 1212 → ¬ v t A B 291 → False := by
  intro p na1204 na1205 na1212 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {0,4,5} {1,3,6} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {0,4,5} {1,3,6} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 6 (by decide)
    rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 103 291 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {0,4,5} {1,3} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({1,3,6} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 3 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1205 (aux1205.mpr bnd)
  · have only_ord : ∀ j ∈ ({1,3,6} : Finset V), Census.bit 35617 2 j ≠ true → j = 1 ∨ j = 6 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1204 (aux1204.mpr hand)
    · exact na1212 (aux1212.mpr hand)

private theorem c45983 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1213 → ¬ v t A B 120 → False := by
  intro p deny
  have mem := (aux1213.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 119 120 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45984 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1213 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux1213.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 130 131 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45986 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1213 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux1213.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45988 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1213 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux1213.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 103 104 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45991 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1214 → ¬ v t A B 112 → False := by
  intro p deny
  have mem := (aux1214.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45992 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1215 → ¬ v t A B 188 → False := by
  intro p deny
  have mem := aux1215.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = {0,2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 0 188 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45993 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1216 → ¬ v t A B 165 → False := by
  intro p deny
  have mem := (aux1216.mp p).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 164 165 (by decide) rfl [0, 1, 2, 3, 4, 0, 3] rfl {3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45994 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1216 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := (aux1216.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 130 131 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45995 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1216 → ¬ v t A B 188 → ¬ v t A B 199 → ¬ v t A B 209 → False := by
  intro p
  have hw := (aux1216.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 37 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 37 72 16)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 199, 209] (by decide +kernel) hw

private theorem c45996 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1217 → ¬ v t A B 163 → False := by
  intro p deny
  have mem := (aux1217.mp p).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 162 163 (by decide) rfl [0, 1, 2, 3, 4, 0, 1] rfl {1,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c45998 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1217 → ¬ v t A B 188 → ¬ v t A B 198 → ¬ v t A B 208 → False := by
  intro p
  have hw := (aux1217.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 37 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 37 66 16)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 198, 208] (by decide +kernel) hw

private theorem c45999 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1218 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := (aux1218.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 1, 3, 0, 4] rfl {1,3} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46000 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1218 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := (aux1218.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 103 104 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46001 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1218 → ¬ v t A B 188 → ¬ v t A B 189 → ¬ v t A B 190 → False := by
  intro p
  have hw := (aux1218.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 37 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 187) h.agree checked matched outB
    (RawIndex.endC2Raw 37 10 16)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [188, 189, 190] (by decide +kernel) hw

private theorem c46002 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1219 → ¬ v t A B 165 → False := by
  intro p; exact (aux1219.mp p).elim

private theorem c46003 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1219 → ¬ v t A B 131 → False := by
  intro p; exact (aux1219.mp p).elim

private theorem c46006 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1219 → ¬ v t A B 115 → False := by
  intro p; exact (aux1219.mp p).elim

private theorem c46007 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1219 → ¬ v t A B 104 → False := by
  intro p; exact (aux1219.mp p).elim

private theorem c46009 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1220 → ¬ v t A B 165 → False := by
  intro p deny
  have mem := ((aux1220.mp p).1 1 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 164 165 (by decide) rfl [0, 1, 2, 3, 4, 0, 3] rfl {3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46010 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1220 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux1220.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 130 131 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46013 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1220 → ¬ v t A B 115 → False := by
  intro p deny
  have mem := ((aux1220.mp p).1 6 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 114 115 (by decide) rfl [0, 1, 2, 1, 3, 0, 4] rfl {1,3} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46014 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1220 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux1220.mp p).1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 103 104 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46018 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1214 → ¬ v t A B 1215 → ¬ v t A B 1216 → ¬ v t A B 1217 → ¬ v t A B 1218 → ¬ v t A B 1219 → ¬ v t A B 1220 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1214.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1215.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1216.mpr h2)
    · exact n2b (aux1217.mpr h2)
    · exact n2c (aux1218.mpr h2)
  · exact n3b (aux1220.mpr h3)

private theorem c46019 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1221 → ¬ v t A B 108 → False := by
  intro p deny
  have mem := (aux1221.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 107 108 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46020 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1221 → ¬ v t A B 131 → False := by
  intro p deny
  have mem := ((aux1221.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 130 131 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46022 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1221 → ¬ v t A B 129 → False := by
  intro p deny
  have mem := ((aux1221.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 128 129 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46023 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1221 → ¬ v t A B 141 → False := by
  intro p deny
  have mem := ((aux1221.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 140 141 (by decide) rfl [0, 1, 2, 3, 0, 4, 1] rfl {1,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46024 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1221 → ¬ v t A B 104 → False := by
  intro p deny
  have mem := ((aux1221.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 103 104 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46027 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 1213 → ¬ v t A B 1214 → ¬ v t A B 1221 → ¬ v t A B 120 → False := by
  intro p na1213 na1214 na1221 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 119 120 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1214 (aux1214.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1213 (aux1213.mpr hand)
    · exact na1221 (aux1221.mpr hand)

private theorem c46028 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 1213 → ¬ v t A B 1214 → ¬ v t A B 1221 → ¬ v t A B 112 → False := by
  intro p na1213 na1214 na1221 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 111 112 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1214 (aux1214.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1213 (aux1213.mpr hand)
    · exact na1221 (aux1221.mpr hand)

private theorem c46029 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 102 → ¬ v t A B 1213 → ¬ v t A B 1214 → ¬ v t A B 1221 → ¬ v t A B 108 → False := by
  intro p na1213 na1214 na1221 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.sep h.cut h.ha h.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) false 101 102 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) false 107 108 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1214 (aux1214.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1213 (aux1213.mpr hand)
    · exact na1221 (aux1221.mpr hand)

private theorem c46030 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1222 → ¬ v t A B 307 → False := by
  intro p deny
  have mem := (aux1222.mp p).1
  rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 119 307 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46031 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1222 → ¬ v t A B 318 → False := by
  intro p deny
  have mem := ((aux1222.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 130 318 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46033 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1222 → ¬ v t A B 316 → False := by
  intro p deny
  have mem := ((aux1222.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46034 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1222 → ¬ v t A B 365 → False := by
  intro p deny
  have mem := ((aux1222.mp p).2.1 3 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide,
      show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 177 365 (by decide) rfl [0, 1, 2, 3, 4, 4, 1] rfl {1,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46035 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1222 → ¬ v t A B 291 → False := by
  intro p deny
  have mem := ((aux1222.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 103 291 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46038 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1223 → ¬ v t A B 299 → False := by
  intro p deny
  have mem := (aux1223.mp p).1
  rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46039 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1224 → ¬ v t A B 1 → False := by
  intro p deny
  have mem := aux1224.mp p
  unfold endC1 at mem
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = {0,2,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) false 0 1 (by decide) rfl [0, 1, 0, 1, 2, 0, 1] rfl {1,3,6} {0,2,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46041 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1225 → ¬ v t A B 318 → False := by
  intro p deny
  have mem := (aux1225.mp p).2.1
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 130 318 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46042 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1225 → ¬ v t A B 1 → ¬ v t A B 12 → ¬ v t A B 22 → False := by
  intro p
  have hw := (aux1225.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 37 by decide,
      show ({1,3,6} : Finset V).erase 1 = Joint.decode 72 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 37 72 16)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 72 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 12, 22] (by decide +kernel) hw

private theorem c46045 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1226 → ¬ v t A B 1 → ¬ v t A B 11 → ¬ v t A B 21 → False := by
  intro p
  have hw := (aux1226.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 37 by decide,
      show ({1,3,6} : Finset V).erase 3 = Joint.decode 66 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 37 66 16)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 66 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 11, 21] (by decide +kernel) hw

private theorem c46046 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1227 → ¬ v t A B 302 → False := by
  intro p deny
  have mem := (aux1227.mp p).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 302 (by decide) rfl [0, 1, 2, 1, 3, 0, 4] rfl {1,3} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46048 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 1227 → ¬ v t A B 1 → ¬ v t A B 2 → ¬ v t A B 3 → False := by
  intro p
  have hw := (aux1227.mp p).2.2
  rw [show insert (2 : V) (({0,4,5} : Finset V).erase 4) = Joint.decode 37 by decide,
      show ({1,3,6} : Finset V).erase 6 = Joint.decode 10 by decide,
      show ({4} : Finset V) = Joint.decode 16 by decide] at hw
  exact RawIndex.positive_of_raw (off := 0) h.agree checked matched outA
    (RawIndex.endC2Raw 37 10 16)
    (fun q => Joint.decode 37 ∈ q ∧ (∃ s ∈ q, Joint.decode 10 ⊆ s) ∧
      ∀ s ∈ q, ¬ ((s ∩ Joint.decode 37).Nonempty ∧ (s ∩ Joint.decode 16).Nonempty))
    (fun _ _ ok hq => RawIndex.endC2Raw_sound ok hq.1 hq.2.1 hq.2.2)
    [1, 2, 3] (by decide +kernel) hw

private theorem c46050 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1228 → ¬ v t A B 318 → False := by
  intro p; exact (aux1228.mp p).elim

private theorem c46053 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1228 → ¬ v t A B 302 → False := by
  intro p; exact (aux1228.mp p).elim

private theorem c46057 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1229 → ¬ v t A B 318 → False := by
  intro p deny
  have mem := ((aux1229.mp p).1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 130 318 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46060 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1229 → ¬ v t A B 302 → False := by
  intro p deny
  have mem := ((aux1229.mp p).1 6 (by decide)).1
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide,
      show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 114 302 (by decide) rfl [0, 1, 2, 1, 3, 0, 4] rfl {1,3} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46065 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1223 → ¬ v t A B 1224 → ¬ v t A B 1225 → ¬ v t A B 1226 → ¬ v t A B 1227 → ¬ v t A B 1228 → ¬ v t A B 1229 → False := by
  intro p n1 n2a n2b n2c _ n3b
  rcases (aux1223.mp p).2 with h1 | ⟨d, hd, h2⟩ | h3
  · exact n1 (aux1224.mpr h1)
  · have hcases : ∀ d ∈ ({1,3,6} : Finset V), d = 1 ∨ d = 3 ∨ d = 6 := by decide
    rcases hcases d hd with rfl | rfl | rfl
    · exact n2a (aux1225.mpr h2)
    · exact n2b (aux1226.mpr h2)
    · exact n2c (aux1227.mpr h2)
  · exact n3b (aux1229.mpr h3)

private theorem c46066 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1230 → ¬ v t A B 295 → False := by
  intro p deny
  have mem := (aux1230.mp p).1
  rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 107 295 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46067 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1230 → ¬ v t A B 318 → False := by
  intro p deny
  have mem := ((aux1230.mp p).2.1 1 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 1 = {3,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 130 318 (by decide) rfl [0, 1, 2, 3, 0, 0, 3] rfl {3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46069 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1230 → ¬ v t A B 316 → False := by
  intro p deny
  have mem := ((aux1230.mp p).2.1 3 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 3 = {1,6} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 128 316 (by decide) rfl [0, 1, 2, 3, 0, 0, 1] rfl {1,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46071 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T} : v t A B 1230 → ¬ v t A B 291 → False := by
  intro p deny
  have mem := ((aux1230.mp p).2.1 6 (by decide)).2
  rw [show ({1,3,6} : Finset V).erase 6 = {1,3} by decide] at mem
  exact deny ((litBoth (t := t) (A := A) (B := B) true 103 291 (by decide) rfl [0, 1, 2, 1, 0, 0, 3] rfl {1,3} {0,4,5} (by unfold matchesPair; decide +kernel)).mpr mem)

private theorem c46074 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 1222 → ¬ v t A B 1223 → ¬ v t A B 1230 → ¬ v t A B 307 → False := by
  intro p na1222 na1223 na1230 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 0 (by decide)
    rw [show ({0,4,5} : Finset V).erase 0 = {4,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 119 307 (by decide) rfl [0, 1, 2, 1, 3, 3, 1] rfl {1,3,6} {4,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1223 (aux1223.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1222 (aux1222.mpr hand)
    · exact na1230 (aux1230.mpr hand)

private theorem c46075 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 1222 → ¬ v t A B 1223 → ¬ v t A B 1230 → ¬ v t A B 299 → False := by
  intro p na1222 na1223 na1230 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 4 (by decide)
    rw [show ({0,4,5} : Finset V).erase 4 = {0,5} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 111 299 (by decide) rfl [0, 1, 2, 1, 3, 0, 1] rfl {1,3,6} {0,5} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1223 (aux1223.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1222 (aux1222.mpr hand)
    · exact na1230 (aux1230.mpr hand)

private theorem c46076 {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (h : TradeIndex.Context G t A B 35617) : v t A B 289 → ¬ v t A B 1222 → ¬ v t A B 1223 → ¬ v t A B 1230 → ¬ v t A B 295 → False := by
  intro p na1222 na1223 na1230 deny
  rcases RevIndex.splitFull h.agree h.crit h.conn h.flip.sep h.flip.cut h.flip.ha h.flip.hb h.alpha
    {1,3,6} {0,4,5} 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    ((litBoth (t := t) (A := A) (B := B) true 101 289 (by decide) rfl [0, 1, 2, 1, 0, 0, 1] rfl {1,3,6} {0,4,5} (by unfold matchesPair; decide +kernel)).mp p) with all|⟨j,hj,⟨edge,none,bnd⟩|⟨nonadj,hand⟩⟩
  · have mem := all 5 (by decide)
    rw [show ({0,4,5} : Finset V).erase 5 = {0,4} by decide] at mem
    exact deny ((litBoth (t := t) (A := A) (B := B) true 107 295 (by decide) rfl [0, 1, 2, 1, 0, 3, 1] rfl {1,3,6} {0,4} (by unfold matchesPair; decide +kernel)).mpr mem)
  · have only_end : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j = true → (∀ u ∈ ({0,4,5} : Finset V).erase j, Census.bit 35617 2 u ≠ true) → j = 4 := by decide +kernel
    rw [only_end j hj edge none] at bnd
    exact na1223 (aux1223.mpr bnd)
  · have only_ord : ∀ j ∈ ({0,4,5} : Finset V), Census.bit 35617 2 j ≠ true → j = 0 ∨ j = 5 := by decide +kernel
    rcases only_ord j hj nonadj with rfl|rfl
    · exact na1222 (aux1222.mpr hand)
    · exact na1230 (aux1230.mpr hand)

theorem exclude {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
    (lit : Route.Literature G) (crit : SevenColour.CriticalAt 6 G) (conn : KConnected 7 G)
    (hc : PaperFour.Cut G T) (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (adj : ∀ i j, G.graph.Adj (t i) (t j) ↔ Census.bit 35617 i j = true) : False := by
  have agree : Realizes G t 35617 := fun x y => (adj x y).symm
  have card : T.card = 7 := by simpa using (Fintype.card_congr t).symm
  have alpha : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3 := by
    intro I sub st
    have := PaperFour.PaletteCriticalSixBound.palette_critical_six_bound G T I crit hc card.le sub st
    omega
  have h : TradeIndex.Context G t A B 35617 :=
    ⟨agree,crit,conn,sep,cut,card_pos.mp (by omega),card_pos.mp (by omega),alpha⟩
  have no := Membership.forbid t h.crit h.sep h.cut ps (Selector.aux t A B lookup (rest t A B))
  exact R35617.unsat (v t A B) (show R35617.Inputs (v t A B) from ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c31 h, c62 h⟩, ⟨c63 h, no 0 (by decide)⟩⟩, ⟨⟨no 1 (by decide), no 2 (by decide)⟩, ⟨no 3 (by decide), no 4 (by decide)⟩⟩⟩, ⟨⟨⟨no 5 (by decide), no 6 (by decide)⟩, ⟨no 7 (by decide), no 9 (by decide)⟩⟩, ⟨⟨no 10 (by decide), no 11 (by decide)⟩, ⟨no 12 (by decide), no 13 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 14 (by decide), no 15 (by decide)⟩, ⟨no 16 (by decide), no 17 (by decide)⟩⟩, ⟨⟨no 19 (by decide), no 20 (by decide)⟩, ⟨no 21 (by decide), no 22 (by decide)⟩⟩⟩, ⟨⟨⟨no 23 (by decide), no 24 (by decide)⟩, ⟨no 25 (by decide), no 26 (by decide)⟩⟩, ⟨⟨no 28 (by decide), no 29 (by decide)⟩, ⟨no 30 (by decide), no 32 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 33 (by decide), no 34 (by decide)⟩, ⟨no 37 (by decide), no 38 (by decide)⟩⟩, ⟨⟨no 39 (by decide), no 40 (by decide)⟩, ⟨no 42 (by decide), no 43 (by decide)⟩⟩⟩, ⟨⟨⟨no 44 (by decide), no 46 (by decide)⟩, ⟨no 47 (by decide), no 48 (by decide)⟩⟩, ⟨⟨no 49 (by decide), no 50 (by decide)⟩, ⟨no 51 (by decide), no 52 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 53 (by decide), no 54 (by decide)⟩, ⟨no 56 (by decide), no 57 (by decide)⟩⟩, ⟨⟨no 58 (by decide), no 59 (by decide)⟩, ⟨no 60 (by decide), no 61 (by decide)⟩⟩⟩, ⟨⟨⟨no 62 (by decide), no 63 (by decide)⟩, ⟨no 64 (by decide), no 65 (by decide)⟩⟩, ⟨⟨no 66 (by decide), no 67 (by decide)⟩, ⟨no 68 (by decide), no 69 (by decide)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨no 74 (by decide), no 75 (by decide)⟩, ⟨no 76 (by decide), no 77 (by decide)⟩⟩, ⟨⟨no 79 (by decide), no 80 (by decide)⟩, ⟨no 81 (by decide), no 83 (by decide)⟩⟩⟩, ⟨⟨⟨no 84 (by decide), no 85 (by decide)⟩, ⟨no 86 (by decide), no 87 (by decide)⟩⟩, ⟨⟨no 88 (by decide), no 89 (by decide)⟩, ⟨no 90 (by decide), no 92 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 93 (by decide), no 94 (by decide)⟩, ⟨no 96 (by decide), no 97 (by decide)⟩⟩, ⟨⟨no 98 (by decide), no 101 (by decide)⟩, ⟨no 102 (by decide), no 103 (by decide)⟩⟩⟩, ⟨⟨⟨no 104 (by decide), no 106 (by decide)⟩, ⟨no 107 (by decide), no 108 (by decide)⟩⟩, ⟨⟨no 110 (by decide), no 111 (by decide)⟩, ⟨no 112 (by decide), no 113 (by decide)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨no 114 (by decide), no 115 (by decide)⟩, ⟨no 117 (by decide), no 118 (by decide)⟩⟩, ⟨⟨no 119 (by decide), no 120 (by decide)⟩, ⟨no 121 (by decide), no 122 (by decide)⟩⟩⟩, ⟨⟨⟨no 123 (by decide), no 128 (by decide)⟩, ⟨no 129 (by decide), no 130 (by decide)⟩⟩, ⟨⟨no 131 (by decide), no 134 (by decide)⟩, ⟨no 136 (by decide), no 137 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨no 138 (by decide), no 140 (by decide)⟩, ⟨no 141 (by decide), no 142 (by decide)⟩⟩, ⟨⟨no 145 (by decide), no 146 (by decide)⟩, ⟨no 147 (by decide), no 148 (by decide)⟩⟩⟩, ⟨⟨⟨no 149 (by decide), no 150 (by decide)⟩, ⟨no 151 (by decide), no 152 (by decide)⟩⟩, ⟨⟨no 153 (by decide), no 154 (by decide)⟩, ⟨no 155 (by decide), no 156 (by decide)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨no 157 (by decide), no 162 (by decide)⟩, ⟨no 163 (by decide), no 164 (by decide)⟩⟩, ⟨⟨no 165 (by decide), no 167 (by decide)⟩, ⟨no 169 (by decide), no 170 (by decide)⟩⟩⟩, ⟨⟨⟨no 172 (by decide), no 173 (by decide)⟩, ⟨no 174 (by decide), no 175 (by decide)⟩⟩, ⟨⟨no 177 (by decide), no 178 (by decide)⟩, ⟨no 179 (by decide), no 180 (by decide)⟩⟩⟩⟩, ⟨⟨⟨⟨row873 h.agree (rest t A B), row874 h.agree (rest t A B)⟩, ⟨row875 h.agree (rest t A B), row876 h.agree (rest t A B)⟩⟩, ⟨⟨row877 h.agree (rest t A B), row879 h.agree (rest t A B)⟩, ⟨row880 h.agree (rest t A B), row881 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row882 h.agree (rest t A B), row883 h.agree (rest t A B)⟩, ⟨row884 h.agree (rest t A B), row885 h.agree (rest t A B)⟩⟩, ⟨⟨row886 h.agree (rest t A B), row887 h.agree (rest t A B)⟩, ⟨row888 h.agree (rest t A B), row904 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row907 h.agree (rest t A B), row919 h.agree (rest t A B)⟩, ⟨row1007 h.agree (rest t A B), row1008 h.agree (rest t A B)⟩⟩, ⟨⟨row1009 h.agree (rest t A B), row1010 h.agree (rest t A B)⟩, ⟨row1011 h.agree (rest t A B), row1015 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1016 h.agree (rest t A B), row1017 h.agree (rest t A B)⟩, ⟨row1018 h.agree (rest t A B), row1019 h.agree (rest t A B)⟩⟩, ⟨⟨row1020 h.agree (rest t A B), row1021 h.agree (rest t A B)⟩, ⟨row1022 h.agree (rest t A B), row1023 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1025 h.agree (rest t A B), row1026 h.agree (rest t A B)⟩, ⟨row1027 h.agree (rest t A B), row1028 h.agree (rest t A B)⟩⟩, ⟨⟨row1031 h.agree (rest t A B), row1032 h.agree (rest t A B)⟩, ⟨row1033 h.agree (rest t A B), row1034 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1037 h.agree (rest t A B), row1038 h.agree (rest t A B)⟩, ⟨row1039 h.agree (rest t A B), row1040 h.agree (rest t A B)⟩⟩, ⟨⟨row1045 h.agree (rest t A B), row1046 h.agree (rest t A B)⟩, ⟨row1054 h.agree (rest t A B), row1056 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1190 h.agree (rest t A B), row1191 h.agree (rest t A B)⟩, ⟨row1192 h.agree (rest t A B), row1195 h.agree (rest t A B)⟩⟩, ⟨⟨row1196 h.agree (rest t A B), row1199 h.agree (rest t A B)⟩, ⟨row1200 h.agree (rest t A B), row1201 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1202 h.agree (rest t A B), row1203 h.agree (rest t A B)⟩, ⟨row1204 h.agree (rest t A B), row1207 h.agree (rest t A B)⟩⟩, ⟨⟨row1208 h.agree (rest t A B), row1209 h.agree (rest t A B)⟩, ⟨row1210 h.agree (rest t A B), row1213 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1214 h.agree (rest t A B), row1215 h.agree (rest t A B)⟩, ⟨row1216 h.agree (rest t A B), row1225 h.agree (rest t A B)⟩⟩, ⟨⟨row1226 h.agree (rest t A B), row1229 h.agree (rest t A B)⟩, ⟨row1258 h.agree (rest t A B), row1264 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1266 h.agree (rest t A B), row1270 h.agree (rest t A B)⟩, ⟨row1272 h.agree (rest t A B), row1361 h.agree (rest t A B)⟩⟩, ⟨⟨row1362 h.agree (rest t A B), row1363 h.agree (rest t A B)⟩, ⟨row1364 h.agree (rest t A B), row1365 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1366 h.agree (rest t A B), row1367 h.agree (rest t A B)⟩, ⟨row1368 h.agree (rest t A B), row1369 h.agree (rest t A B)⟩⟩, ⟨⟨row1370 h.agree (rest t A B), row1372 h.agree (rest t A B)⟩, ⟨row1374 h.agree (rest t A B), row1375 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1378 h.agree (rest t A B), row1379 h.agree (rest t A B)⟩, ⟨row1380 h.agree (rest t A B), row1383 h.agree (rest t A B)⟩⟩, ⟨⟨row1384 h.agree (rest t A B), row1385 h.agree (rest t A B)⟩, ⟨row1386 h.agree (rest t A B), row1390 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1392 h.agree (rest t A B), row1395 h.agree (rest t A B)⟩, ⟨row1397 h.agree (rest t A B), row1398 h.agree (rest t A B)⟩⟩, ⟨⟨row1399 h.agree (rest t A B), row1400 h.agree (rest t A B)⟩, ⟨row1401 h.agree (rest t A B), row1402 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1405 h.agree (rest t A B), row1407 h.agree (rest t A B)⟩, ⟨row1408 h.agree (rest t A B), row1409 h.agree (rest t A B)⟩⟩, ⟨⟨row1410 h.agree (rest t A B), row1418 h.agree (rest t A B)⟩, ⟨row1589 h.agree (rest t A B), row1590 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row1591 h.agree (rest t A B), row1592 h.agree (rest t A B)⟩, ⟨row1593 h.agree (rest t A B), row1594 h.agree (rest t A B)⟩⟩, ⟨⟨row1595 h.agree (rest t A B), row1596 h.agree (rest t A B)⟩, ⟨row1597 h.agree (rest t A B), row1598 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1599 h.agree (rest t A B), row1600 h.agree (rest t A B)⟩, ⟨row1601 h.agree (rest t A B), row1602 h.agree (rest t A B)⟩⟩, ⟨⟨row1603 h.agree (rest t A B), row1604 h.agree (rest t A B)⟩, ⟨row1607 h.agree (rest t A B), row1608 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1609 h.agree (rest t A B), row1610 h.agree (rest t A B)⟩, ⟨row1613 h.agree (rest t A B), row1614 h.agree (rest t A B)⟩⟩, ⟨⟨row1615 h.agree (rest t A B), row1616 h.agree (rest t A B)⟩, ⟨row1625 h.agree (rest t A B), row1626 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1642 h.agree (rest t A B), row1644 h.agree (rest t A B)⟩, ⟨row1645 h.agree (rest t A B), row1653 h.agree (rest t A B)⟩⟩, ⟨⟨row1666 h.agree (rest t A B), row1673 h.agree (rest t A B)⟩, ⟨row1761 h.agree (rest t A B), row1762 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row1763 h.agree (rest t A B), row1764 h.agree (rest t A B)⟩, ⟨row1765 h.agree (rest t A B), row1766 h.agree (rest t A B)⟩⟩, ⟨⟨row1767 h.agree (rest t A B), row1768 h.agree (rest t A B)⟩, ⟨row1769 h.agree (rest t A B), row1770 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1773 h.agree (rest t A B), row1774 h.agree (rest t A B)⟩, ⟨row1777 h.agree (rest t A B), row1778 h.agree (rest t A B)⟩⟩, ⟨⟨row1779 h.agree (rest t A B), row1782 h.agree (rest t A B)⟩, ⟨row1783 h.agree (rest t A B), row1784 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row1785 h.agree (rest t A B), row1786 h.agree (rest t A B)⟩, ⟨row1787 h.agree (rest t A B), row1792 h.agree (rest t A B)⟩⟩, ⟨⟨row1795 h.agree (rest t A B), row1797 h.agree (rest t A B)⟩, ⟨row1798 h.agree (rest t A B), row1799 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1800 h.agree (rest t A B), row1801 h.agree (rest t A B)⟩, ⟨row1802 h.agree (rest t A B), row1803 h.agree (rest t A B)⟩⟩, ⟨⟨row1804 h.agree (rest t A B), row1806 h.agree (rest t A B)⟩, ⟨row1807 h.agree (rest t A B), row1808 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row1809 h.agree (rest t A B), row1810 h.agree (rest t A B)⟩, ⟨row1812 h.agree (rest t A B), row1991 h.agree (rest t A B)⟩⟩, ⟨⟨row1992 h.agree (rest t A B), row1993 h.agree (rest t A B)⟩, ⟨row1994 h.agree (rest t A B), row1995 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row1996 h.agree (rest t A B), row1997 h.agree (rest t A B)⟩, ⟨row1998 h.agree (rest t A B), row1999 h.agree (rest t A B)⟩⟩, ⟨⟨row2000 h.agree (rest t A B), row2003 h.agree (rest t A B)⟩, ⟨row2004 h.agree (rest t A B), row2005 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2006 h.agree (rest t A B), row2011 h.agree (rest t A B)⟩, ⟨row2012 h.agree (rest t A B), row2013 h.agree (rest t A B)⟩⟩, ⟨⟨row2014 h.agree (rest t A B), row2021 h.agree (rest t A B)⟩, ⟨row2022 h.agree (rest t A B), row2024 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2026 h.agree (rest t A B), row2033 h.agree (rest t A B)⟩, ⟨row2034 h.agree (rest t A B), row2036 h.agree (rest t A B)⟩⟩, ⟨⟨row2037 h.agree (rest t A B), row2038 h.agree (rest t A B)⟩, ⟨row2039 h.agree (rest t A B), row2048 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2125 h.agree (rest t A B), row2126 h.agree (rest t A B)⟩, ⟨row2127 h.agree (rest t A B), row2128 h.agree (rest t A B)⟩⟩, ⟨⟨row2129 h.agree (rest t A B), row2130 h.agree (rest t A B)⟩, ⟨row2131 h.agree (rest t A B), row2133 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2134 h.agree (rest t A B), row2136 h.agree (rest t A B)⟩, ⟨row2137 h.agree (rest t A B), row2139 h.agree (rest t A B)⟩⟩, ⟨⟨row2140 h.agree (rest t A B), row2141 h.agree (rest t A B)⟩, ⟨row2145 h.agree (rest t A B), row2147 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2149 h.agree (rest t A B), row2150 h.agree (rest t A B)⟩, ⟨row2151 h.agree (rest t A B), row2152 h.agree (rest t A B)⟩⟩, ⟨⟨row2153 h.agree (rest t A B), row2157 h.agree (rest t A B)⟩, ⟨row2158 h.agree (rest t A B), row2175 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2307 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row2308 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row2309 h.agree (rest t A B), row2310 h.agree (rest t A B)⟩⟩, ⟨⟨row2311 h.agree (rest t A B), row2312 h.agree (rest t A B)⟩, ⟨row2313 h.agree (rest t A B), row2314 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row2315 h.agree (rest t A B), row2316 h.agree (rest t A B)⟩, ⟨row2317 h.agree (rest t A B), row2318 h.agree (rest t A B)⟩⟩, ⟨⟨row2319 h.agree (rest t A B), row2320 h.agree (rest t A B)⟩, ⟨row2321 h.agree (rest t A B), row2322 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2323 h.agree (rest t A B), row2324 h.agree (rest t A B)⟩, ⟨row2339 h.agree (rest t A B), row2344 h.agree (rest t A B)⟩⟩, ⟨⟨row2351 h.agree (rest t A B), row2356 h.agree (rest t A B)⟩, ⟨row2362 h.agree (rest t A B), row2364 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2443 h.agree (rest t A B), row2444 h.agree (rest t A B)⟩, ⟨row2445 h.agree (rest t A B), row2446 h.agree (rest t A B)⟩⟩, ⟨⟨row2448 h.agree (rest t A B), row2451 h.agree (rest t A B)⟩, ⟨row2452 h.agree (rest t A B), row2453 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2454 h.agree (rest t A B), row2455 h.agree (rest t A B)⟩, ⟨row2456 h.agree (rest t A B), row2457 h.agree (rest t A B)⟩⟩, ⟨⟨row2458 h.agree (rest t A B), row2464 h.agree (rest t A B)⟩, ⟨row2467 h.agree (rest t A B), row2468 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2469 h.agree (rest t A B), row2470 h.agree (rest t A B)⟩, ⟨row2472 h.agree (rest t A B), row2473 h.agree (rest t A B)⟩⟩, ⟨⟨row2475 h.agree (rest t A B), row2476 h.agree (rest t A B)⟩, ⟨row2479 h.agree (rest t A B), row2480 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2548 h.agree (rest t A B), row2625 h.agree (rest t A B)⟩, ⟨row2626 h.agree (rest t A B), row2631 h.agree (rest t A B)⟩⟩, ⟨⟨row2632 h.agree (rest t A B), row2633 h.agree (rest t A B)⟩, ⟨row2634 h.agree (rest t A B), row2635 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2636 h.agree (rest t A B), row2637 h.agree (rest t A B)⟩, ⟨row2638 h.agree (rest t A B), row2639 h.agree (rest t A B)⟩⟩, ⟨⟨row2640 h.agree (rest t A B), row2641 h.agree (rest t A B)⟩, ⟨row2643 h.agree (rest t A B), row2644 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2647 h.agree (rest t A B), row2649 h.agree (rest t A B)⟩, ⟨row2650 h.agree (rest t A B), row2662 h.agree (rest t A B)⟩⟩, ⟨⟨row2666 h.agree (rest t A B), row2674 h.agree (rest t A B)⟩, ⟨row2677 h.agree (rest t A B), row2678 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row2692 h.agree (rest t A B), row2699 h.agree (rest t A B)⟩, ⟨row2704 h.agree (rest t A B), row2797 h.agree (rest t A B)⟩⟩, ⟨⟨row2798 h.agree (rest t A B), row2799 h.agree (rest t A B)⟩, ⟨row2800 h.agree (rest t A B), row2801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2802 h.agree (rest t A B), row2803 h.agree (rest t A B)⟩, ⟨row2804 h.agree (rest t A B), row2805 h.agree (rest t A B)⟩⟩, ⟨⟨row2806 h.agree (rest t A B), row2810 h.agree (rest t A B)⟩, ⟨row2814 h.agree (rest t A B), row2815 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row2816 h.agree (rest t A B), row2820 h.agree (rest t A B)⟩, ⟨row2822 h.agree (rest t A B), row2823 h.agree (rest t A B)⟩⟩, ⟨⟨row2824 h.agree (rest t A B), row2825 h.agree (rest t A B)⟩, ⟨row2827 h.agree (rest t A B), row2831 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row2833 h.agree (rest t A B), row2834 h.agree (rest t A B)⟩, ⟨row2835 h.agree (rest t A B), row2836 h.agree (rest t A B)⟩⟩, ⟨⟨row2837 h.agree (rest t A B), row2838 h.agree (rest t A B)⟩, ⟨row2841 h.agree (rest t A B), row2845 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row2846 h.agree (rest t A B), row3025 h.agree (rest t A B)⟩, ⟨row3026 h.agree (rest t A B), row3027 h.agree (rest t A B)⟩⟩, ⟨⟨row3028 h.agree (rest t A B), row3029 h.agree (rest t A B)⟩, ⟨row3030 h.agree (rest t A B), row3032 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3034 h.agree (rest t A B), row3035 h.agree (rest t A B)⟩, ⟨row3036 h.agree (rest t A B), row3037 h.agree (rest t A B)⟩⟩, ⟨⟨row3038 h.agree (rest t A B), row3039 h.agree (rest t A B)⟩, ⟨row3043 h.agree (rest t A B), row3044 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3045 h.agree (rest t A B), row3046 h.agree (rest t A B)⟩, ⟨row3049 h.agree (rest t A B), row3050 h.agree (rest t A B)⟩⟩, ⟨⟨row3053 h.agree (rest t A B), row3054 h.agree (rest t A B)⟩, ⟨row3075 h.agree (rest t A B), row3104 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3197 h.agree (rest t A B), row3198 h.agree (rest t A B)⟩, ⟨row3199 h.agree (rest t A B), row3200 h.agree (rest t A B)⟩⟩, ⟨⟨row3201 h.agree (rest t A B), row3202 h.agree (rest t A B)⟩, ⟨row3203 h.agree (rest t A B), row3204 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row3205 h.agree (rest t A B), row3206 h.agree (rest t A B)⟩, ⟨row3207 h.agree (rest t A B), row3209 h.agree (rest t A B)⟩⟩, ⟨⟨row3215 h.agree (rest t A B), row3216 h.agree (rest t A B)⟩, ⟨row3219 h.agree (rest t A B), row3220 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3221 h.agree (rest t A B), row3222 h.agree (rest t A B)⟩, ⟨row3226 h.agree (rest t A B), row3227 h.agree (rest t A B)⟩⟩, ⟨⟨row3230 h.agree (rest t A B), row3231 h.agree (rest t A B)⟩, ⟨row3232 h.agree (rest t A B), row3233 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3234 h.agree (rest t A B), row3236 h.agree (rest t A B)⟩, ⟨row3240 h.agree (rest t A B), row3243 h.agree (rest t A B)⟩⟩, ⟨⟨row3244 h.agree (rest t A B), row3245 h.agree (rest t A B)⟩, ⟨row3246 h.agree (rest t A B), row3425 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3426 h.agree (rest t A B), row3427 h.agree (rest t A B)⟩, ⟨row3428 h.agree (rest t A B), row3431 h.agree (rest t A B)⟩⟩, ⟨⟨row3432 h.agree (rest t A B), row3433 h.agree (rest t A B)⟩, ⟨row3434 h.agree (rest t A B), row3435 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3436 h.agree (rest t A B), row3439 h.agree (rest t A B)⟩, ⟨row3440 h.agree (rest t A B), row3441 h.agree (rest t A B)⟩⟩, ⟨⟨row3442 h.agree (rest t A B), row3448 h.agree (rest t A B)⟩, ⟨row3460 h.agree (rest t A B), row3462 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3464 h.agree (rest t A B), row3472 h.agree (rest t A B)⟩, ⟨row3500 h.agree (rest t A B), row3561 h.agree (rest t A B)⟩⟩, ⟨⟨row3562 h.agree (rest t A B), row3563 h.agree (rest t A B)⟩, ⟨row3564 h.agree (rest t A B), row3565 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3566 h.agree (rest t A B), row3568 h.agree (rest t A B)⟩, ⟨row3570 h.agree (rest t A B), row3571 h.agree (rest t A B)⟩⟩, ⟨⟨row3572 h.agree (rest t A B), row3573 h.agree (rest t A B)⟩, ⟨row3574 h.agree (rest t A B), row3575 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3576 h.agree (rest t A B), row3578 h.agree (rest t A B)⟩, ⟨row3580 h.agree (rest t A B), row3581 h.agree (rest t A B)⟩⟩, ⟨⟨row3584 h.agree (rest t A B), row3585 h.agree (rest t A B)⟩, ⟨row3587 h.agree (rest t A B), row3588 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row3590 h.agree (rest t A B), row3592 h.agree (rest t A B)⟩, ⟨row3593 h.agree (rest t A B), row3594 h.agree (rest t A B)⟩⟩, ⟨⟨row3609 h.agree (rest t A B), row3654 h.agree (rest t A B)⟩, ⟨row3743 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row3744 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row3745 h.agree (rest t A B), row3746 h.agree (rest t A B)⟩, ⟨row3751 h.agree (rest t A B), row3752 h.agree (rest t A B)⟩⟩, ⟨⟨row3753 h.agree (rest t A B), row3754 h.agree (rest t A B)⟩, ⟨row3755 h.agree (rest t A B), row3756 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row3758 h.agree (rest t A B), row3759 h.agree (rest t A B)⟩, ⟨row3760 h.agree (rest t A B), row3779 h.agree (rest t A B)⟩⟩, ⟨⟨row3788 h.agree (rest t A B), row3792 h.agree (rest t A B)⟩, ⟨row3797 h.agree (rest t A B), row3801 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3802 h.agree (rest t A B), row3879 h.agree (rest t A B)⟩, ⟨row3880 h.agree (rest t A B), row3881 h.agree (rest t A B)⟩⟩, ⟨⟨row3882 h.agree (rest t A B), row3884 h.agree (rest t A B)⟩, ⟨row3888 h.agree (rest t A B), row3891 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row3892 h.agree (rest t A B), row3893 h.agree (rest t A B)⟩, ⟨row3894 h.agree (rest t A B), row3895 h.agree (rest t A B)⟩⟩, ⟨⟨row3896 h.agree (rest t A B), row3898 h.agree (rest t A B)⟩, ⟨row3900 h.agree (rest t A B), row3901 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row3902 h.agree (rest t A B), row3903 h.agree (rest t A B)⟩, ⟨row3904 h.agree (rest t A B), row3907 h.agree (rest t A B)⟩⟩, ⟨⟨row3908 h.agree (rest t A B), row3914 h.agree (rest t A B)⟩, ⟨row4061 h.agree (rest t A B), row4062 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4063 h.agree (rest t A B), row4070 h.agree (rest t A B)⟩, ⟨row4071 h.agree (rest t A B), row4072 h.agree (rest t A B)⟩⟩, ⟨⟨row4073 h.agree (rest t A B), row4074 h.agree (rest t A B)⟩, ⟨row4075 h.agree (rest t A B), row4076 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4077 h.agree (rest t A B), row4078 h.agree (rest t A B)⟩, ⟨row4083 h.agree (rest t A B), row4084 h.agree (rest t A B)⟩⟩, ⟨⟨row4085 h.agree (rest t A B), row4100 h.agree (rest t A B)⟩, ⟨row4124 h.agree (rest t A B), row4128 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row4136 h.agree (rest t A B), row4140 h.agree (rest t A B)⟩, ⟨row4152 h.agree (rest t A B), row4233 h.agree (rest t A B)⟩⟩, ⟨⟨row4234 h.agree (rest t A B), row4235 h.agree (rest t A B)⟩, ⟨row4236 h.agree (rest t A B), row4237 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4238 h.agree (rest t A B), row4245 h.agree (rest t A B)⟩, ⟨row4249 h.agree (rest t A B), row4250 h.agree (rest t A B)⟩⟩, ⟨⟨row4251 h.agree (rest t A B), row4252 h.agree (rest t A B)⟩, ⟨row4255 h.agree (rest t A B), row4256 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4257 h.agree (rest t A B), row4258 h.agree (rest t A B)⟩, ⟨row4262 h.agree (rest t A B), row4268 h.agree (rest t A B)⟩⟩, ⟨⟨row4274 h.agree (rest t A B), row4282 h.agree (rest t A B)⟩, ⟨row4461 h.agree (rest t A B), row4462 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4464 h.agree (rest t A B), row4471 h.agree (rest t A B)⟩, ⟨row4472 h.agree (rest t A B), row4473 h.agree (rest t A B)⟩⟩, ⟨⟨row4474 h.agree (rest t A B), row4475 h.agree (rest t A B)⟩, ⟨row4477 h.agree (rest t A B), row4478 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row4483 h.agree (rest t A B), row4484 h.agree (rest t A B)⟩, ⟨row4486 h.agree (rest t A B), row4538 h.agree (rest t A B)⟩⟩, ⟨⟨row4633 h.agree (rest t A B), row4634 h.agree (rest t A B)⟩, ⟨row4635 h.agree (rest t A B), row4636 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4637 h.agree (rest t A B), row4638 h.agree (rest t A B)⟩, ⟨row4640 h.agree (rest t A B), row4644 h.agree (rest t A B)⟩⟩, ⟨⟨row4648 h.agree (rest t A B), row4650 h.agree (rest t A B)⟩, ⟨row4652 h.agree (rest t A B), row4656 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row4659 h.agree (rest t A B), row4660 h.agree (rest t A B)⟩, ⟨row4664 h.agree (rest t A B), row4666 h.agree (rest t A B)⟩⟩, ⟨⟨row4667 h.agree (rest t A B), row4668 h.agree (rest t A B)⟩, ⟨row4675 h.agree (rest t A B), row4676 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4681 h.agree (rest t A B), row4682 h.agree (rest t A B)⟩, ⟨row4861 h.agree (rest t A B), row4862 h.agree (rest t A B)⟩⟩, ⟨⟨row4863 h.agree (rest t A B), row4864 h.agree (rest t A B)⟩, ⟨row4866 h.agree (rest t A B), row4868 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row4869 h.agree (rest t A B), row4870 h.agree (rest t A B)⟩, ⟨row4871 h.agree (rest t A B), row4872 h.agree (rest t A B)⟩⟩, ⟨⟨row4875 h.agree (rest t A B), row4876 h.agree (rest t A B)⟩, ⟨row4877 h.agree (rest t A B), row4878 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row4886 h.agree (rest t A B), row4909 h.agree (rest t A B)⟩, ⟨row4910 h.agree (rest t A B), row4997 h.agree (rest t A B)⟩⟩, ⟨⟨row4998 h.agree (rest t A B), row4999 h.agree (rest t A B)⟩, ⟨row5000 h.agree (rest t A B), row5004 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5005 h.agree (rest t A B), row5008 h.agree (rest t A B)⟩, ⟨row5010 h.agree (rest t A B), row5011 h.agree (rest t A B)⟩⟩, ⟨⟨row5012 h.agree (rest t A B), row5014 h.agree (rest t A B)⟩, ⟨row5015 h.agree (rest t A B), row5017 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5018 h.agree (rest t A B), row5020 h.agree (rest t A B)⟩, ⟨row5021 h.agree (rest t A B), row5025 h.agree (rest t A B)⟩⟩, ⟨⟨row5027 h.agree (rest t A B), row5028 h.agree (rest t A B)⟩, ⟨row5030 h.agree (rest t A B), row5043 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row5044 h.agree (rest t A B), row5090 h.agree (rest t A B)⟩, ⟨row5179 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row5180 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row5185 h.agree (rest t A B), row5186 h.agree (rest t A B)⟩, ⟨row5187 h.agree (rest t A B), row5188 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5220 h.agree (rest t A B), row5305 h.agree (rest t A B)⟩, ⟨row5306 h.agree (rest t A B), row5308 h.agree (rest t A B)⟩⟩, ⟨⟨row5316 h.agree (rest t A B), row5328 h.agree (rest t A B)⟩, ⟨row5347 h.agree (rest t A B), row5355 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row5511 h.agree (rest t A B), row5512 h.agree (rest t A B)⟩, ⟨row5515 h.agree (rest t A B), row5516 h.agree (rest t A B)⟩⟩, ⟨⟨row5542 h.agree (rest t A B), row5625 h.agree (rest t A B)⟩, ⟨row5630 h.agree (rest t A B), row5634 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row5637 h.agree (rest t A B), row5656 h.agree (rest t A B)⟩, ⟨row5679 h.agree (rest t A B), row5680 h.agree (rest t A B)⟩⟩, ⟨⟨row5845 h.agree (rest t A B), row5853 h.agree (rest t A B)⟩, ⟨row5854 h.agree (rest t A B), row5855 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row5856 h.agree (rest t A B), row5858 h.agree (rest t A B)⟩, ⟨row5948 h.agree (rest t A B), row6027 h.agree (rest t A B)⟩⟩, ⟨⟨row6028 h.agree (rest t A B), row6029 h.agree (rest t A B)⟩, ⟨row6031 h.agree (rest t A B), row6032 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6040 h.agree (rest t A B), row6217 h.agree (rest t A B)⟩, ⟨row6218 h.agree (rest t A B), row6221 h.agree (rest t A B)⟩⟩, ⟨⟨row6222 h.agree (rest t A B), row6225 h.agree (rest t A B)⟩, ⟨row6226 h.agree (rest t A B), row6308 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row6391 h.agree (rest t A B), row6395 h.agree (rest t A B)⟩, ⟨row6396 h.agree (rest t A B), row6398 h.agree (rest t A B)⟩⟩, ⟨⟨row6402 h.agree (rest t A B), row6565 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row6566 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row6567 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6569 h.agree (rest t A B), row6582 h.agree (rest t A B)⟩, ⟨row6592 h.agree (rest t A B), row6685 h.agree (rest t A B)⟩⟩, ⟨⟨row6688 h.agree (rest t A B), row6690 h.agree (rest t A B)⟩, ⟨row6693 h.agree (rest t A B), row6694 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row6702 h.agree (rest t A B), row6708 h.agree (rest t A B)⟩, ⟨row6710 h.agree (rest t A B), row6714 h.agree (rest t A B)⟩⟩, ⟨⟨row6716 h.agree (rest t A B), row6720 h.agree (rest t A B)⟩, ⟨row6722 h.agree (rest t A B), row6736 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row6739 h.agree (rest t A B), row6897 h.agree (rest t A B)⟩, ⟨row6901 h.agree (rest t A B), row6912 h.agree (rest t A B)⟩⟩, ⟨⟨row6920 h.agree (rest t A B), row7009 h.agree (rest t A B)⟩, ⟨row7010 h.agree (rest t A B), row7016 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7017 h.agree (rest t A B), row7018 h.agree (rest t A B)⟩, ⟨row7042 h.agree (rest t A B), row7044 h.agree (rest t A B)⟩⟩, ⟨⟨row7056 h.agree (rest t A B), row7106 h.agree (rest t A B)⟩, ⟨row7230 h.agree (rest t A B), row7239 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7255 h.agree (rest t A B), row7411 h.agree (rest t A B)⟩, ⟨row7412 h.agree (rest t A B), row7423 h.agree (rest t A B)⟩⟩, ⟨⟨row7599 h.agree (rest t A B), row7600 h.agree (rest t A B)⟩, ⟨row7623 h.agree (rest t A B), row7777 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row7778 h.agree (rest t A B), row7789 h.agree (rest t A B)⟩, ⟨row7951 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row7952 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row7953 h.agree (rest t A B), row7954 h.agree (rest t A B)⟩, ⟨row7955 h.agree (rest t A B), row7956 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7957 h.agree (rest t A B), row7958 h.agree (rest t A B)⟩, ⟨row7960 h.agree (rest t A B), row7961 h.agree (rest t A B)⟩⟩, ⟨⟨row7962 h.agree (rest t A B), row7963 h.agree (rest t A B)⟩, ⟨row7964 h.agree (rest t A B), row7965 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row7966 h.agree (rest t A B), row7967 h.agree (rest t A B)⟩, ⟨row7968 h.agree (rest t A B), row7969 h.agree (rest t A B)⟩⟩, ⟨⟨row7970 h.agree (rest t A B), row7971 h.agree (rest t A B)⟩, ⟨row7972 h.agree (rest t A B), row7975 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row7976 h.agree (rest t A B), row7977 h.agree (rest t A B)⟩, ⟨row7978 h.agree (rest t A B), row7979 h.agree (rest t A B)⟩⟩, ⟨⟨row7980 h.agree (rest t A B), row7981 h.agree (rest t A B)⟩, ⟨row7982 h.agree (rest t A B), row7983 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row7984 h.agree (rest t A B), row7992 h.agree (rest t A B)⟩, ⟨row8007 h.agree (rest t A B), row8095 h.agree (rest t A B)⟩⟩, ⟨⟨row8096 h.agree (rest t A B), row8097 h.agree (rest t A B)⟩, ⟨row8098 h.agree (rest t A B), row8099 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8100 h.agree (rest t A B), row8101 h.agree (rest t A B)⟩, ⟨row8102 h.agree (rest t A B), row8103 h.agree (rest t A B)⟩⟩, ⟨⟨row8104 h.agree (rest t A B), row8106 h.agree (rest t A B)⟩, ⟨row8108 h.agree (rest t A B), row8111 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8112 h.agree (rest t A B), row8113 h.agree (rest t A B)⟩, ⟨row8114 h.agree (rest t A B), row8115 h.agree (rest t A B)⟩⟩, ⟨⟨row8117 h.agree (rest t A B), row8118 h.agree (rest t A B)⟩, ⟨row8119 h.agree (rest t A B), row8120 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8121 h.agree (rest t A B), row8123 h.agree (rest t A B)⟩, ⟨row8124 h.agree (rest t A B), row8125 h.agree (rest t A B)⟩⟩, ⟨⟨row8129 h.agree (rest t A B), row8130 h.agree (rest t A B)⟩, ⟨row8131 h.agree (rest t A B), row8133 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row8134 h.agree (rest t A B), row8135 h.agree (rest t A B)⟩, ⟨row8136 h.agree (rest t A B), row8137 h.agree (rest t A B)⟩⟩, ⟨⟨row8138 h.agree (rest t A B), row8146 h.agree (rest t A B)⟩, ⟨row8201 h.agree (rest t A B), row8285 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8286 h.agree (rest t A B), row8287 h.agree (rest t A B)⟩, ⟨row8288 h.agree (rest t A B), row8289 h.agree (rest t A B)⟩⟩, ⟨⟨row8290 h.agree (rest t A B), row8291 h.agree (rest t A B)⟩, ⟨row8292 h.agree (rest t A B), row8293 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8294 h.agree (rest t A B), row8297 h.agree (rest t A B)⟩, ⟨row8298 h.agree (rest t A B), row8300 h.agree (rest t A B)⟩⟩, ⟨⟨row8301 h.agree (rest t A B), row8302 h.agree (rest t A B)⟩, ⟨row8304 h.agree (rest t A B), row8306 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8307 h.agree (rest t A B), row8308 h.agree (rest t A B)⟩, ⟨row8310 h.agree (rest t A B), row8315 h.agree (rest t A B)⟩⟩, ⟨⟨row8316 h.agree (rest t A B), row8317 h.agree (rest t A B)⟩, ⟨row8318 h.agree (rest t A B), row8319 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8320 h.agree (rest t A B), row8322 h.agree (rest t A B)⟩, ⟨row8323 h.agree (rest t A B), row8324 h.agree (rest t A B)⟩⟩, ⟨⟨row8325 h.agree (rest t A B), row8326 h.agree (rest t A B)⟩, ⟨row8327 h.agree (rest t A B), row8328 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8475 h.agree (rest t A B), row8476 h.agree (rest t A B)⟩, ⟨row8477 h.agree (rest t A B), row8478 h.agree (rest t A B)⟩⟩, ⟨⟨row8479 h.agree (rest t A B), row8480 h.agree (rest t A B)⟩, ⟨row8482 h.agree (rest t A B), row8483 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8484 h.agree (rest t A B), row8485 h.agree (rest t A B)⟩, ⟨row8486 h.agree (rest t A B), row8487 h.agree (rest t A B)⟩⟩, ⟨⟨row8488 h.agree (rest t A B), row8489 h.agree (rest t A B)⟩, ⟨row8490 h.agree (rest t A B), row8491 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8492 h.agree (rest t A B), row8493 h.agree (rest t A B)⟩, ⟨row8494 h.agree (rest t A B), row8495 h.agree (rest t A B)⟩⟩, ⟨⟨row8496 h.agree (rest t A B), row8497 h.agree (rest t A B)⟩, ⟨row8499 h.agree (rest t A B), row8500 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row8501 h.agree (rest t A B), row8504 h.agree (rest t A B)⟩, ⟨row8511 h.agree (rest t A B), row8515 h.agree (rest t A B)⟩⟩, ⟨⟨row8516 h.agree (rest t A B), row8629 h.agree (rest t A B)⟩, ⟨row8630 h.agree (rest t A B), row8631 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8632 h.agree (rest t A B), row8635 h.agree (rest t A B)⟩, ⟨row8636 h.agree (rest t A B), row8637 h.agree (rest t A B)⟩⟩, ⟨⟨row8638 h.agree (rest t A B), row8639 h.agree (rest t A B)⟩, ⟨row8640 h.agree (rest t A B), row8641 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row8642 h.agree (rest t A B), row8643 h.agree (rest t A B)⟩, ⟨row8644 h.agree (rest t A B), row8653 h.agree (rest t A B)⟩⟩, ⟨⟨row8663 h.agree (rest t A B), row8689 h.agree (rest t A B)⟩, ⟨row8805 h.agree (rest t A B), row8806 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8809 h.agree (rest t A B), row8810 h.agree (rest t A B)⟩, ⟨row8813 h.agree (rest t A B), row8814 h.agree (rest t A B)⟩⟩, ⟨⟨row8815 h.agree (rest t A B), row8816 h.agree (rest t A B)⟩, ⟨row8817 h.agree (rest t A B), row8818 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row8819 h.agree (rest t A B), row8820 h.agree (rest t A B)⟩, ⟨row8823 h.agree (rest t A B), row8824 h.agree (rest t A B)⟩⟩, ⟨⟨row8825 h.agree (rest t A B), row8826 h.agree (rest t A B)⟩, ⟨row8829 h.agree (rest t A B), row8830 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row8841 h.agree (rest t A B), row8845 h.agree (rest t A B)⟩, ⟨row8872 h.agree (rest t A B), row9011 h.agree (rest t A B)⟩⟩, ⟨⟨row9012 h.agree (rest t A B), row9013 h.agree (rest t A B)⟩, ⟨row9014 h.agree (rest t A B), row9016 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9017 h.agree (rest t A B), row9018 h.agree (rest t A B)⟩, ⟨row9019 h.agree (rest t A B), row9020 h.agree (rest t A B)⟩⟩, ⟨⟨row9021 h.agree (rest t A B), row9022 h.agree (rest t A B)⟩, ⟨row9023 h.agree (rest t A B), row9025 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9026 h.agree (rest t A B), row9029 h.agree (rest t A B)⟩, ⟨row9030 h.agree (rest t A B), row9031 h.agree (rest t A B)⟩⟩, ⟨⟨row9032 h.agree (rest t A B), row9035 h.agree (rest t A B)⟩, ⟨row9036 h.agree (rest t A B), row9037 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row9038 h.agree (rest t A B), row9047 h.agree (rest t A B)⟩, ⟨row9048 h.agree (rest t A B), row9051 h.agree (rest t A B)⟩⟩, ⟨⟨row9052 h.agree (rest t A B), row9221 h.agree (rest t A B)⟩, ⟨row9222 h.agree (rest t A B), row9223 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9224 h.agree (rest t A B), row9225 h.agree (rest t A B)⟩, ⟨row9226 h.agree (rest t A B), row9227 h.agree (rest t A B)⟩⟩, ⟨⟨row9228 h.agree (rest t A B), row9229 h.agree (rest t A B)⟩, ⟨row9230 h.agree (rest t A B), row9233 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9234 h.agree (rest t A B), row9235 h.agree (rest t A B)⟩, ⟨row9236 h.agree (rest t A B), row9241 h.agree (rest t A B)⟩⟩, ⟨⟨row9242 h.agree (rest t A B), row9245 h.agree (rest t A B)⟩, ⟨row9251 h.agree (rest t A B), row9253 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9256 h.agree (rest t A B), row9257 h.agree (rest t A B)⟩, ⟨row9263 h.agree (rest t A B), row9264 h.agree (rest t A B)⟩⟩, ⟨⟨row9266 h.agree (rest t A B), row9355 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row9356 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row9359 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9360 h.agree (rest t A B), row9361 h.agree (rest t A B)⟩, ⟨row9362 h.agree (rest t A B), row9363 h.agree (rest t A B)⟩⟩, ⟨⟨row9364 h.agree (rest t A B), row9365 h.agree (rest t A B)⟩, ⟨row9366 h.agree (rest t A B), row9367 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9368 h.agree (rest t A B), row9379 h.agree (rest t A B)⟩, ⟨row9385 h.agree (rest t A B), row9386 h.agree (rest t A B)⟩⟩, ⟨⟨row9390 h.agree (rest t A B), row9393 h.agree (rest t A B)⟩, ⟨row9394 h.agree (rest t A B), row9479 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9480 h.agree (rest t A B), row9481 h.agree (rest t A B)⟩, ⟨row9482 h.agree (rest t A B), row9483 h.agree (rest t A B)⟩⟩, ⟨⟨row9484 h.agree (rest t A B), row9485 h.agree (rest t A B)⟩, ⟨row9487 h.agree (rest t A B), row9488 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9492 h.agree (rest t A B), row9494 h.agree (rest t A B)⟩, ⟨row9495 h.agree (rest t A B), row9496 h.agree (rest t A B)⟩⟩, ⟨⟨row9497 h.agree (rest t A B), row9498 h.agree (rest t A B)⟩, ⟨row9504 h.agree (rest t A B), row9656 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row9657 h.agree (rest t A B), row9658 h.agree (rest t A B)⟩, ⟨row9661 h.agree (rest t A B), row9662 h.agree (rest t A B)⟩⟩, ⟨⟨row9663 h.agree (rest t A B), row9664 h.agree (rest t A B)⟩, ⟨row9666 h.agree (rest t A B), row9667 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9668 h.agree (rest t A B), row9669 h.agree (rest t A B)⟩, ⟨row9670 h.agree (rest t A B), row9673 h.agree (rest t A B)⟩⟩, ⟨⟨row9674 h.agree (rest t A B), row9690 h.agree (rest t A B)⟩, ⟨row9695 h.agree (rest t A B), row9700 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row9703 h.agree (rest t A B), row9704 h.agree (rest t A B)⟩, ⟨row9707 h.agree (rest t A B), row9709 h.agree (rest t A B)⟩⟩, ⟨⟨row9725 h.agree (rest t A B), row9726 h.agree (rest t A B)⟩, ⟨row9831 h.agree (rest t A B), row9832 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9833 h.agree (rest t A B), row9834 h.agree (rest t A B)⟩, ⟨row9835 h.agree (rest t A B), row9836 h.agree (rest t A B)⟩⟩, ⟨⟨row9837 h.agree (rest t A B), row9838 h.agree (rest t A B)⟩, ⟨row9839 h.agree (rest t A B), row9840 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row9841 h.agree (rest t A B), row9842 h.agree (rest t A B)⟩, ⟨row9845 h.agree (rest t A B), row9848 h.agree (rest t A B)⟩⟩, ⟨⟨row9852 h.agree (rest t A B), row9867 h.agree (rest t A B)⟩, ⟨row9875 h.agree (rest t A B), row9876 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row9991 h.agree (rest t A B), row9992 h.agree (rest t A B)⟩, ⟨row9993 h.agree (rest t A B), row9994 h.agree (rest t A B)⟩⟩, ⟨⟨row9995 h.agree (rest t A B), row9996 h.agree (rest t A B)⟩, ⟨row9997 h.agree (rest t A B), row9998 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10001 h.agree (rest t A B), row10002 h.agree (rest t A B)⟩, ⟨row10003 h.agree (rest t A B), row10004 h.agree (rest t A B)⟩⟩, ⟨⟨row10008 h.agree (rest t A B), row10010 h.agree (rest t A B)⟩, ⟨row10013 h.agree (rest t A B), row10014 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10017 h.agree (rest t A B), row10018 h.agree (rest t A B)⟩, ⟨row10019 h.agree (rest t A B), row10020 h.agree (rest t A B)⟩⟩, ⟨⟨row10022 h.agree (rest t A B), row10023 h.agree (rest t A B)⟩, ⟨row10024 h.agree (rest t A B), row10032 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row10035 h.agree (rest t A B), row10036 h.agree (rest t A B)⟩, ⟨row10038 h.agree (rest t A B), row10177 h.agree (rest t A B)⟩⟩, ⟨⟨row10178 h.agree (rest t A B), row10179 h.agree (rest t A B)⟩, ⟨row10180 h.agree (rest t A B), row10182 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10183 h.agree (rest t A B), row10184 h.agree (rest t A B)⟩, ⟨row10185 h.agree (rest t A B), row10189 h.agree (rest t A B)⟩⟩, ⟨⟨row10190 h.agree (rest t A B), row10192 h.agree (rest t A B)⟩, ⟨row10193 h.agree (rest t A B), row10194 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10196 h.agree (rest t A B), row10197 h.agree (rest t A B)⟩, ⟨row10198 h.agree (rest t A B), row10202 h.agree (rest t A B)⟩⟩, ⟨⟨row10205 h.agree (rest t A B), row10206 h.agree (rest t A B)⟩, ⟨row10208 h.agree (rest t A B), row10211 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10212 h.agree (rest t A B), row10213 h.agree (rest t A B)⟩, ⟨row10214 h.agree (rest t A B), row10216 h.agree (rest t A B)⟩⟩, ⟨⟨row10217 h.agree (rest t A B), row10218 h.agree (rest t A B)⟩, ⟨row10221 h.agree (rest t A B), row10224 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10225 h.agree (rest t A B), row10226 h.agree (rest t A B)⟩, ⟨row10401 h.agree (rest t A B), row10402 h.agree (rest t A B)⟩⟩, ⟨⟨row10403 h.agree (rest t A B), row10404 h.agree (rest t A B)⟩, ⟨row10406 h.agree (rest t A B), row10407 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10408 h.agree (rest t A B), row10410 h.agree (rest t A B)⟩, ⟨row10413 h.agree (rest t A B), row10414 h.agree (rest t A B)⟩⟩, ⟨⟨row10421 h.agree (rest t A B), row10422 h.agree (rest t A B)⟩, ⟨row10424 h.agree (rest t A B), row10430 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10433 h.agree (rest t A B), row10438 h.agree (rest t A B)⟩, ⟨row10439 h.agree (rest t A B), row10440 h.agree (rest t A B)⟩⟩, ⟨⟨row10442 h.agree (rest t A B), row10443 h.agree (rest t A B)⟩, ⟨row10444 h.agree (rest t A B), row10445 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10446 h.agree (rest t A B), row10448 h.agree (rest t A B)⟩, ⟨row10449 h.agree (rest t A B), row10450 h.agree (rest t A B)⟩⟩, ⟨⟨row10625 h.agree (rest t A B), row10626 h.agree (rest t A B)⟩, ⟨row10627 h.agree (rest t A B), row10628 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row10629 h.agree (rest t A B), row10630 h.agree (rest t A B)⟩, ⟨row10632 h.agree (rest t A B), row10633 h.agree (rest t A B)⟩⟩, ⟨⟨row10634 h.agree (rest t A B), row10635 h.agree (rest t A B)⟩, ⟨row10636 h.agree (rest t A B), row10637 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10638 h.agree (rest t A B), row10640 h.agree (rest t A B)⟩, ⟨row10641 h.agree (rest t A B), row10642 h.agree (rest t A B)⟩⟩, ⟨⟨row10643 h.agree (rest t A B), row10644 h.agree (rest t A B)⟩, ⟨row10645 h.agree (rest t A B), row10646 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row10650 h.agree (rest t A B), row10652 h.agree (rest t A B)⟩, ⟨row10655 h.agree (rest t A B), row10656 h.agree (rest t A B)⟩⟩, ⟨⟨row10657 h.agree (rest t A B), row10658 h.agree (rest t A B)⟩, ⟨row10659 h.agree (rest t A B), row10660 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10670 h.agree (rest t A B), row10672 h.agree (rest t A B)⟩, ⟨row10779 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row10780 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row10782 h.agree (rest t A B), row10783 h.agree (rest t A B)⟩, ⟨row10784 h.agree (rest t A B), row10798 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row10806 h.agree (rest t A B), row10900 h.agree (rest t A B)⟩, ⟨row10901 h.agree (rest t A B), row10902 h.agree (rest t A B)⟩⟩, ⟨⟨row10904 h.agree (rest t A B), row10908 h.agree (rest t A B)⟩, ⟨row10924 h.agree (rest t A B), row10928 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row10930 h.agree (rest t A B), row10944 h.agree (rest t A B)⟩, ⟨row10952 h.agree (rest t A B), row11110 h.agree (rest t A B)⟩⟩, ⟨⟨row11113 h.agree (rest t A B), row11114 h.agree (rest t A B)⟩, ⟨row11128 h.agree (rest t A B), row11132 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row11224 h.agree (rest t A B), row11226 h.agree (rest t A B)⟩, ⟨row11228 h.agree (rest t A B), row11229 h.agree (rest t A B)⟩⟩, ⟨⟨row11230 h.agree (rest t A B), row11232 h.agree (rest t A B)⟩, ⟨row11238 h.agree (rest t A B), row11252 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11256 h.agree (rest t A B), row11444 h.agree (rest t A B)⟩, ⟨row11458 h.agree (rest t A B), row11459 h.agree (rest t A B)⟩⟩, ⟨⟨row11460 h.agree (rest t A B), row11530 h.agree (rest t A B)⟩, ⟨row11546 h.agree (rest t A B), row11626 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row11632 h.agree (rest t A B), row11633 h.agree (rest t A B)⟩, ⟨row11636 h.agree (rest t A B), row11640 h.agree (rest t A B)⟩⟩, ⟨⟨row11662 h.agree (rest t A B), row11812 h.agree (rest t A B)⟩, ⟨row11814 h.agree (rest t A B), row11826 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row11830 h.agree (rest t A B), row11839 h.agree (rest t A B)⟩, ⟨row11888 h.agree (rest t A B), row11990 h.agree (rest t A B)⟩⟩, ⟨⟨row11992 h.agree (rest t A B), row11997 h.agree (rest t A B)⟩, ⟨row11998 h.agree (rest t A B), row12004 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12030 h.agree (rest t A B), row12165 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row12166 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row12167 h.agree (rest t A B)⟩⟩, ⟨⟨row12168 h.agree (rest t A B), row12169 h.agree (rest t A B)⟩, ⟨row12170 h.agree (rest t A B), row12171 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12172 h.agree (rest t A B), row12174 h.agree (rest t A B)⟩, ⟨row12175 h.agree (rest t A B), row12176 h.agree (rest t A B)⟩⟩, ⟨⟨row12177 h.agree (rest t A B), row12178 h.agree (rest t A B)⟩, ⟨row12179 h.agree (rest t A B), row12180 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12181 h.agree (rest t A B), row12183 h.agree (rest t A B)⟩, ⟨row12184 h.agree (rest t A B), row12186 h.agree (rest t A B)⟩⟩, ⟨⟨row12189 h.agree (rest t A B), row12190 h.agree (rest t A B)⟩, ⟨row12191 h.agree (rest t A B), row12192 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12193 h.agree (rest t A B), row12194 h.agree (rest t A B)⟩, ⟨row12197 h.agree (rest t A B), row12198 h.agree (rest t A B)⟩⟩, ⟨⟨row12309 h.agree (rest t A B), row12310 h.agree (rest t A B)⟩, ⟨row12311 h.agree (rest t A B), row12312 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12313 h.agree (rest t A B), row12314 h.agree (rest t A B)⟩, ⟨row12315 h.agree (rest t A B), row12316 h.agree (rest t A B)⟩⟩, ⟨⟨row12317 h.agree (rest t A B), row12318 h.agree (rest t A B)⟩, ⟨row12320 h.agree (rest t A B), row12322 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12325 h.agree (rest t A B), row12326 h.agree (rest t A B)⟩, ⟨row12327 h.agree (rest t A B), row12328 h.agree (rest t A B)⟩⟩, ⟨⟨row12329 h.agree (rest t A B), row12331 h.agree (rest t A B)⟩, ⟨row12332 h.agree (rest t A B), row12333 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row12334 h.agree (rest t A B), row12335 h.agree (rest t A B)⟩, ⟨row12336 h.agree (rest t A B), row12339 h.agree (rest t A B)⟩⟩, ⟨⟨row12341 h.agree (rest t A B), row12342 h.agree (rest t A B)⟩, ⟨row12343 h.agree (rest t A B), row12344 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12345 h.agree (rest t A B), row12346 h.agree (rest t A B)⟩, ⟨row12347 h.agree (rest t A B), row12348 h.agree (rest t A B)⟩⟩, ⟨⟨row12350 h.agree (rest t A B), row12360 h.agree (rest t A B)⟩, ⟨row12415 h.agree (rest t A B), row12499 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12500 h.agree (rest t A B), row12501 h.agree (rest t A B)⟩, ⟨row12502 h.agree (rest t A B), row12503 h.agree (rest t A B)⟩⟩, ⟨⟨row12504 h.agree (rest t A B), row12505 h.agree (rest t A B)⟩, ⟨row12506 h.agree (rest t A B), row12507 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12508 h.agree (rest t A B), row12510 h.agree (rest t A B)⟩, ⟨row12511 h.agree (rest t A B), row12515 h.agree (rest t A B)⟩⟩, ⟨⟨row12517 h.agree (rest t A B), row12520 h.agree (rest t A B)⟩, ⟨row12521 h.agree (rest t A B), row12522 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row12524 h.agree (rest t A B), row12525 h.agree (rest t A B)⟩, ⟨row12526 h.agree (rest t A B), row12529 h.agree (rest t A B)⟩⟩, ⟨⟨row12530 h.agree (rest t A B), row12532 h.agree (rest t A B)⟩, ⟨row12535 h.agree (rest t A B), row12536 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12539 h.agree (rest t A B), row12540 h.agree (rest t A B)⟩, ⟨row12541 h.agree (rest t A B), row12542 h.agree (rest t A B)⟩⟩, ⟨⟨row12558 h.agree (rest t A B), row12560 h.agree (rest t A B)⟩, ⟨row12588 h.agree (rest t A B), row12604 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12689 h.agree (rest t A B), row12690 h.agree (rest t A B)⟩, ⟨row12691 h.agree (rest t A B), row12692 h.agree (rest t A B)⟩⟩, ⟨⟨row12693 h.agree (rest t A B), row12694 h.agree (rest t A B)⟩, ⟨row12697 h.agree (rest t A B), row12698 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12699 h.agree (rest t A B), row12701 h.agree (rest t A B)⟩, ⟨row12702 h.agree (rest t A B), row12703 h.agree (rest t A B)⟩⟩, ⟨⟨row12705 h.agree (rest t A B), row12706 h.agree (rest t A B)⟩, ⟨row12708 h.agree (rest t A B), row12713 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row12714 h.agree (rest t A B), row12715 h.agree (rest t A B)⟩, ⟨row12716 h.agree (rest t A B), row12717 h.agree (rest t A B)⟩⟩, ⟨⟨row12718 h.agree (rest t A B), row12727 h.agree (rest t A B)⟩, ⟨row12728 h.agree (rest t A B), row12843 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12844 h.agree (rest t A B), row12845 h.agree (rest t A B)⟩, ⟨row12846 h.agree (rest t A B), row12847 h.agree (rest t A B)⟩⟩, ⟨⟨row12848 h.agree (rest t A B), row12849 h.agree (rest t A B)⟩, ⟨row12850 h.agree (rest t A B), row12851 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row12852 h.agree (rest t A B), row12853 h.agree (rest t A B)⟩, ⟨row12854 h.agree (rest t A B), row12855 h.agree (rest t A B)⟩⟩, ⟨⟨row12856 h.agree (rest t A B), row12857 h.agree (rest t A B)⟩, ⟨row12858 h.agree (rest t A B), row12867 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row12896 h.agree (rest t A B), row13017 h.agree (rest t A B)⟩, ⟨row13018 h.agree (rest t A B), row13023 h.agree (rest t A B)⟩⟩, ⟨⟨row13024 h.agree (rest t A B), row13025 h.agree (rest t A B)⟩, ⟨row13027 h.agree (rest t A B), row13028 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13029 h.agree (rest t A B), row13030 h.agree (rest t A B)⟩, ⟨row13031 h.agree (rest t A B), row13032 h.agree (rest t A B)⟩⟩, ⟨⟨row13033 h.agree (rest t A B), row13034 h.agree (rest t A B)⟩, ⟨row13035 h.agree (rest t A B), row13036 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13039 h.agree (rest t A B), row13040 h.agree (rest t A B)⟩, ⟨row13041 h.agree (rest t A B), row13042 h.agree (rest t A B)⟩⟩, ⟨⟨row13053 h.agree (rest t A B), row13056 h.agree (rest t A B)⟩, ⟨row13066 h.agree (rest t A B), row13082 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13084 h.agree (rest t A B), row13094 h.agree (rest t A B)⟩, ⟨row13116 h.agree (rest t A B), row13225 h.agree (rest t A B)⟩⟩, ⟨⟨row13226 h.agree (rest t A B), row13227 h.agree (rest t A B)⟩, ⟨row13228 h.agree (rest t A B), row13229 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13230 h.agree (rest t A B), row13232 h.agree (rest t A B)⟩, ⟨row13235 h.agree (rest t A B), row13236 h.agree (rest t A B)⟩⟩, ⟨⟨row13237 h.agree (rest t A B), row13239 h.agree (rest t A B)⟩, ⟨row13243 h.agree (rest t A B), row13244 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row13245 h.agree (rest t A B), row13246 h.agree (rest t A B)⟩, ⟨row13249 h.agree (rest t A B), row13250 h.agree (rest t A B)⟩⟩, ⟨⟨row13251 h.agree (rest t A B), row13253 h.agree (rest t A B)⟩, ⟨row13254 h.agree (rest t A B), row13265 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13300 h.agree (rest t A B), row13433 h.agree (rest t A B)⟩, ⟨row13434 h.agree (rest t A B), row13436 h.agree (rest t A B)⟩⟩, ⟨⟨row13439 h.agree (rest t A B), row13440 h.agree (rest t A B)⟩, ⟨row13441 h.agree (rest t A B), row13442 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13443 h.agree (rest t A B), row13444 h.agree (rest t A B)⟩, ⟨row13447 h.agree (rest t A B), row13448 h.agree (rest t A B)⟩⟩, ⟨⟨row13449 h.agree (rest t A B), row13450 h.agree (rest t A B)⟩, ⟨row13459 h.agree (rest t A B), row13465 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13466 h.agree (rest t A B), row13497 h.agree (rest t A B)⟩, ⟨row13569 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row13570 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row13571 h.agree (rest t A B), row13573 h.agree (rest t A B)⟩, ⟨row13574 h.agree (rest t A B), row13575 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row13576 h.agree (rest t A B), row13577 h.agree (rest t A B)⟩, ⟨row13578 h.agree (rest t A B), row13579 h.agree (rest t A B)⟩⟩, ⟨⟨row13580 h.agree (rest t A B), row13583 h.agree (rest t A B)⟩, ⟨row13584 h.agree (rest t A B), row13599 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13600 h.agree (rest t A B), row13601 h.agree (rest t A B)⟩, ⟨row13602 h.agree (rest t A B), row13607 h.agree (rest t A B)⟩⟩, ⟨⟨row13608 h.agree (rest t A B), row13619 h.agree (rest t A B)⟩, ⟨row13620 h.agree (rest t A B), row13693 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13694 h.agree (rest t A B), row13695 h.agree (rest t A B)⟩, ⟨row13696 h.agree (rest t A B), row13697 h.agree (rest t A B)⟩⟩, ⟨⟨row13698 h.agree (rest t A B), row13699 h.agree (rest t A B)⟩, ⟨row13700 h.agree (rest t A B), row13701 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13702 h.agree (rest t A B), row13705 h.agree (rest t A B)⟩, ⟨row13706 h.agree (rest t A B), row13707 h.agree (rest t A B)⟩⟩, ⟨⟨row13708 h.agree (rest t A B), row13711 h.agree (rest t A B)⟩, ⟨row13712 h.agree (rest t A B), row13739 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row13869 h.agree (rest t A B), row13870 h.agree (rest t A B)⟩, ⟨row13873 h.agree (rest t A B), row13874 h.agree (rest t A B)⟩⟩, ⟨⟨row13875 h.agree (rest t A B), row13876 h.agree (rest t A B)⟩, ⟨row13877 h.agree (rest t A B), row13879 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row13880 h.agree (rest t A B), row13881 h.agree (rest t A B)⟩, ⟨row13882 h.agree (rest t A B), row13883 h.agree (rest t A B)⟩⟩, ⟨⟨row13884 h.agree (rest t A B), row13885 h.agree (rest t A B)⟩, ⟨row13886 h.agree (rest t A B), row13911 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row13921 h.agree (rest t A B), row13936 h.agree (rest t A B)⟩, ⟨row14045 h.agree (rest t A B), row14046 h.agree (rest t A B)⟩⟩, ⟨⟨row14047 h.agree (rest t A B), row14048 h.agree (rest t A B)⟩, ⟨row14049 h.agree (rest t A B), row14050 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14051 h.agree (rest t A B), row14052 h.agree (rest t A B)⟩, ⟨row14053 h.agree (rest t A B), row14054 h.agree (rest t A B)⟩⟩, ⟨⟨row14055 h.agree (rest t A B), row14056 h.agree (rest t A B)⟩, ⟨row14060 h.agree (rest t A B), row14078 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14083 h.agree (rest t A B), row14084 h.agree (rest t A B)⟩, ⟨row14086 h.agree (rest t A B), row14205 h.agree (rest t A B)⟩⟩, ⟨⟨row14206 h.agree (rest t A B), row14207 h.agree (rest t A B)⟩, ⟨row14208 h.agree (rest t A B), row14209 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14210 h.agree (rest t A B), row14211 h.agree (rest t A B)⟩, ⟨row14212 h.agree (rest t A B), row14214 h.agree (rest t A B)⟩⟩, ⟨⟨row14215 h.agree (rest t A B), row14216 h.agree (rest t A B)⟩, ⟨row14219 h.agree (rest t A B), row14221 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14224 h.agree (rest t A B), row14226 h.agree (rest t A B)⟩, ⟨row14227 h.agree (rest t A B), row14228 h.agree (rest t A B)⟩⟩, ⟨⟨row14229 h.agree (rest t A B), row14231 h.agree (rest t A B)⟩, ⟨row14232 h.agree (rest t A B), row14233 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14237 h.agree (rest t A B), row14238 h.agree (rest t A B)⟩, ⟨row14247 h.agree (rest t A B), row14248 h.agree (rest t A B)⟩⟩, ⟨⟨row14391 h.agree (rest t A B), row14392 h.agree (rest t A B)⟩, ⟨row14393 h.agree (rest t A B), row14394 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row14395 h.agree (rest t A B), row14397 h.agree (rest t A B)⟩, ⟨row14398 h.agree (rest t A B), row14399 h.agree (rest t A B)⟩⟩, ⟨⟨row14400 h.agree (rest t A B), row14403 h.agree (rest t A B)⟩, ⟨row14409 h.agree (rest t A B), row14410 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14414 h.agree (rest t A B), row14416 h.agree (rest t A B)⟩, ⟨row14417 h.agree (rest t A B), row14418 h.agree (rest t A B)⟩⟩, ⟨⟨row14419 h.agree (rest t A B), row14421 h.agree (rest t A B)⟩, ⟨row14422 h.agree (rest t A B), row14423 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14426 h.agree (rest t A B), row14431 h.agree (rest t A B)⟩, ⟨row14432 h.agree (rest t A B), row14434 h.agree (rest t A B)⟩⟩, ⟨⟨row14437 h.agree (rest t A B), row14438 h.agree (rest t A B)⟩, ⟨row14439 h.agree (rest t A B), row14440 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14615 h.agree (rest t A B), row14616 h.agree (rest t A B)⟩, ⟨row14617 h.agree (rest t A B), row14618 h.agree (rest t A B)⟩⟩, ⟨⟨row14620 h.agree (rest t A B), row14621 h.agree (rest t A B)⟩, ⟨row14622 h.agree (rest t A B), row14623 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row14624 h.agree (rest t A B), row14625 h.agree (rest t A B)⟩, ⟨row14626 h.agree (rest t A B), row14628 h.agree (rest t A B)⟩⟩, ⟨⟨row14632 h.agree (rest t A B), row14635 h.agree (rest t A B)⟩, ⟨row14636 h.agree (rest t A B), row14637 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14640 h.agree (rest t A B), row14642 h.agree (rest t A B)⟩, ⟨row14644 h.agree (rest t A B), row14645 h.agree (rest t A B)⟩⟩, ⟨⟨row14646 h.agree (rest t A B), row14647 h.agree (rest t A B)⟩, ⟨row14651 h.agree (rest t A B), row14653 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14654 h.agree (rest t A B), row14655 h.agree (rest t A B)⟩, ⟨row14656 h.agree (rest t A B), row14657 h.agree (rest t A B)⟩⟩, ⟨⟨row14658 h.agree (rest t A B), row14659 h.agree (rest t A B)⟩, ⟨row14660 h.agree (rest t A B), row14662 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14674 h.agree (rest t A B), row14839 h.agree (rest t A B)⟩, ⟨row14840 h.agree (rest t A B), row14841 h.agree (rest t A B)⟩⟩, ⟨⟨row14842 h.agree (rest t A B), row14843 h.agree (rest t A B)⟩, ⟨row14844 h.agree (rest t A B), row14846 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row14847 h.agree (rest t A B), row14848 h.agree (rest t A B)⟩, ⟨row14849 h.agree (rest t A B), row14851 h.agree (rest t A B)⟩⟩, ⟨⟨row14852 h.agree (rest t A B), row14856 h.agree (rest t A B)⟩, ⟨row14857 h.agree (rest t A B), row14860 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row14862 h.agree (rest t A B), row14865 h.agree (rest t A B)⟩, ⟨row14866 h.agree (rest t A B), row14867 h.agree (rest t A B)⟩⟩, ⟨⟨row14868 h.agree (rest t A B), row14869 h.agree (rest t A B)⟩, ⟨row14872 h.agree (rest t A B), row14873 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row14874 h.agree (rest t A B), row14993 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row14994 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row14995 h.agree (rest t A B)⟩⟩, ⟨⟨row14996 h.agree (rest t A B), row14997 h.agree (rest t A B)⟩, ⟨row14998 h.agree (rest t A B), row14999 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15000 h.agree (rest t A B), row15003 h.agree (rest t A B)⟩, ⟨row15005 h.agree (rest t A B), row15007 h.agree (rest t A B)⟩⟩, ⟨⟨row15008 h.agree (rest t A B), row15009 h.agree (rest t A B)⟩, ⟨row15010 h.agree (rest t A B), row15011 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15013 h.agree (rest t A B), row15015 h.agree (rest t A B)⟩, ⟨row15016 h.agree (rest t A B), row15017 h.agree (rest t A B)⟩⟩, ⟨⟨row15019 h.agree (rest t A B), row15020 h.agree (rest t A B)⟩, ⟨row15021 h.agree (rest t A B), row15025 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15026 h.agree (rest t A B), row15065 h.agree (rest t A B)⟩, ⟨row15137 h.agree (rest t A B), row15138 h.agree (rest t A B)⟩⟩, ⟨⟨row15139 h.agree (rest t A B), row15140 h.agree (rest t A B)⟩, ⟨row15141 h.agree (rest t A B), row15142 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15143 h.agree (rest t A B), row15144 h.agree (rest t A B)⟩, ⟨row15145 h.agree (rest t A B), row15149 h.agree (rest t A B)⟩⟩, ⟨⟨row15151 h.agree (rest t A B), row15157 h.agree (rest t A B)⟩, ⟨row15158 h.agree (rest t A B), row15159 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15160 h.agree (rest t A B), row15161 h.agree (rest t A B)⟩, ⟨row15164 h.agree (rest t A B), row15165 h.agree (rest t A B)⟩⟩, ⟨⟨row15173 h.agree (rest t A B), row15175 h.agree (rest t A B)⟩, ⟨row15176 h.agree (rest t A B), row15197 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row15327 h.agree (rest t A B), row15328 h.agree (rest t A B)⟩, ⟨row15329 h.agree (rest t A B), row15330 h.agree (rest t A B)⟩⟩, ⟨⟨row15331 h.agree (rest t A B), row15332 h.agree (rest t A B)⟩, ⟨row15333 h.agree (rest t A B), row15335 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15336 h.agree (rest t A B), row15339 h.agree (rest t A B)⟩, ⟨row15340 h.agree (rest t A B), row15341 h.agree (rest t A B)⟩⟩, ⟨⟨row15345 h.agree (rest t A B), row15349 h.agree (rest t A B)⟩, ⟨row15350 h.agree (rest t A B), row15351 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15352 h.agree (rest t A B), row15353 h.agree (rest t A B)⟩, ⟨row15354 h.agree (rest t A B), row15355 h.agree (rest t A B)⟩⟩, ⟨⟨row15358 h.agree (rest t A B), row15360 h.agree (rest t A B)⟩, ⟨row15361 h.agree (rest t A B), row15363 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15364 h.agree (rest t A B), row15367 h.agree (rest t A B)⟩, ⟨row15369 h.agree (rest t A B), row15373 h.agree (rest t A B)⟩⟩, ⟨⟨row15375 h.agree (rest t A B), row15517 h.agree (rest t A B)⟩, ⟨row15518 h.agree (rest t A B), row15519 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row15520 h.agree (rest t A B), row15525 h.agree (rest t A B)⟩, ⟨row15528 h.agree (rest t A B), row15529 h.agree (rest t A B)⟩⟩, ⟨⟨row15530 h.agree (rest t A B), row15535 h.agree (rest t A B)⟩, ⟨row15537 h.agree (rest t A B), row15542 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15543 h.agree (rest t A B), row15545 h.agree (rest t A B)⟩, ⟨row15546 h.agree (rest t A B), row15553 h.agree (rest t A B)⟩⟩, ⟨⟨row15554 h.agree (rest t A B), row15671 h.agree (rest t A B)⟩, ⟨row15672 h.agree (rest t A B), row15677 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row15678 h.agree (rest t A B), row15679 h.agree (rest t A B)⟩, ⟨row15680 h.agree (rest t A B), row15681 h.agree (rest t A B)⟩⟩, ⟨⟨row15683 h.agree (rest t A B), row15685 h.agree (rest t A B)⟩, ⟨row15686 h.agree (rest t A B), row15695 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15696 h.agree (rest t A B), row15706 h.agree (rest t A B)⟩, ⟨row15714 h.agree (rest t A B), row15845 h.agree (rest t A B)⟩⟩, ⟨⟨row15846 h.agree (rest t A B), row15847 h.agree (rest t A B)⟩, ⟨row15848 h.agree (rest t A B), row15851 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row15852 h.agree (rest t A B), row15854 h.agree (rest t A B)⟩, ⟨row15855 h.agree (rest t A B), row15856 h.agree (rest t A B)⟩⟩, ⟨⟨row15857 h.agree (rest t A B), row15858 h.agree (rest t A B)⟩, ⟨row15859 h.agree (rest t A B), row15861 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row15862 h.agree (rest t A B), row15863 h.agree (rest t A B)⟩, ⟨row15864 h.agree (rest t A B), row15867 h.agree (rest t A B)⟩⟩, ⟨⟨row15868 h.agree (rest t A B), row15869 h.agree (rest t A B)⟩, ⟨row15912 h.agree (rest t A B), row16053 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16054 h.agree (rest t A B), row16056 h.agree (rest t A B)⟩, ⟨row16058 h.agree (rest t A B), row16063 h.agree (rest t A B)⟩⟩, ⟨⟨row16064 h.agree (rest t A B), row16065 h.agree (rest t A B)⟩, ⟨row16067 h.agree (rest t A B), row16068 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16069 h.agree (rest t A B), row16070 h.agree (rest t A B)⟩, ⟨row16071 h.agree (rest t A B), row16075 h.agree (rest t A B)⟩⟩, ⟨⟨row16076 h.agree (rest t A B), row16077 h.agree (rest t A B)⟩, ⟨row16095 h.agree (rest t A B), row16116 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16120 h.agree (rest t A B), row16261 h.agree (rest t A B)⟩, ⟨row16262 h.agree (rest t A B), row16263 h.agree (rest t A B)⟩⟩, ⟨⟨row16264 h.agree (rest t A B), row16265 h.agree (rest t A B)⟩, ⟨row16266 h.agree (rest t A B), row16267 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16268 h.agree (rest t A B), row16269 h.agree (rest t A B)⟩, ⟨row16270 h.agree (rest t A B), row16271 h.agree (rest t A B)⟩⟩, ⟨⟨row16272 h.agree (rest t A B), row16275 h.agree (rest t A B)⟩, ⟨row16276 h.agree (rest t A B), row16277 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16278 h.agree (rest t A B), row16281 h.agree (rest t A B)⟩, ⟨row16287 h.agree (rest t A B), row16298 h.agree (rest t A B)⟩⟩, ⟨⟨row16397 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row16398 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row16399 h.agree (rest t A B), row16400 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16401 h.agree (rest t A B), row16402 h.agree (rest t A B)⟩, ⟨row16403 h.agree (rest t A B), row16404 h.agree (rest t A B)⟩⟩, ⟨⟨row16405 h.agree (rest t A B), row16406 h.agree (rest t A B)⟩, ⟨row16409 h.agree (rest t A B), row16411 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row16421 h.agree (rest t A B), row16427 h.agree (rest t A B)⟩, ⟨row16521 h.agree (rest t A B), row16522 h.agree (rest t A B)⟩⟩, ⟨⟨row16525 h.agree (rest t A B), row16527 h.agree (rest t A B)⟩, ⟨row16528 h.agree (rest t A B), row16529 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16530 h.agree (rest t A B), row16531 h.agree (rest t A B)⟩, ⟨row16533 h.agree (rest t A B), row16537 h.agree (rest t A B)⟩⟩, ⟨⟨row16539 h.agree (rest t A B), row16540 h.agree (rest t A B)⟩, ⟨row16545 h.agree (rest t A B), row16547 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row16568 h.agree (rest t A B), row16577 h.agree (rest t A B)⟩, ⟨row16697 h.agree (rest t A B), row16698 h.agree (rest t A B)⟩⟩, ⟨⟨row16701 h.agree (rest t A B), row16702 h.agree (rest t A B)⟩, ⟨row16703 h.agree (rest t A B), row16705 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16707 h.agree (rest t A B), row16708 h.agree (rest t A B)⟩, ⟨row16709 h.agree (rest t A B), row16711 h.agree (rest t A B)⟩⟩, ⟨⟨row16713 h.agree (rest t A B), row16714 h.agree (rest t A B)⟩, ⟨row16745 h.agree (rest t A B), row16756 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row16873 h.agree (rest t A B), row16877 h.agree (rest t A B)⟩, ⟨row16878 h.agree (rest t A B), row16879 h.agree (rest t A B)⟩⟩, ⟨⟨row16880 h.agree (rest t A B), row16881 h.agree (rest t A B)⟩, ⟨row16882 h.agree (rest t A B), row16883 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row16884 h.agree (rest t A B), row16889 h.agree (rest t A B)⟩, ⟨row16904 h.agree (rest t A B), row16905 h.agree (rest t A B)⟩⟩, ⟨⟨row16907 h.agree (rest t A B), row16909 h.agree (rest t A B)⟩, ⟨row17033 h.agree (rest t A B), row17034 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17035 h.agree (rest t A B), row17036 h.agree (rest t A B)⟩, ⟨row17037 h.agree (rest t A B), row17041 h.agree (rest t A B)⟩⟩, ⟨⟨row17045 h.agree (rest t A B), row17046 h.agree (rest t A B)⟩, ⟨row17047 h.agree (rest t A B), row17051 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17054 h.agree (rest t A B), row17056 h.agree (rest t A B)⟩, ⟨row17061 h.agree (rest t A B), row17062 h.agree (rest t A B)⟩⟩, ⟨⟨row17063 h.agree (rest t A B), row17065 h.agree (rest t A B)⟩, ⟨row17066 h.agree (rest t A B), row17073 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row17130 h.agree (rest t A B), row17219 h.agree (rest t A B)⟩, ⟨row17220 h.agree (rest t A B), row17221 h.agree (rest t A B)⟩⟩, ⟨⟨row17222 h.agree (rest t A B), row17223 h.agree (rest t A B)⟩, ⟨row17224 h.agree (rest t A B), row17225 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17227 h.agree (rest t A B), row17228 h.agree (rest t A B)⟩, ⟨row17230 h.agree (rest t A B), row17231 h.agree (rest t A B)⟩⟩, ⟨⟨row17232 h.agree (rest t A B), row17233 h.agree (rest t A B)⟩, ⟨row17234 h.agree (rest t A B), row17235 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17237 h.agree (rest t A B), row17238 h.agree (rest t A B)⟩, ⟨row17243 h.agree (rest t A B), row17245 h.agree (rest t A B)⟩⟩, ⟨⟨row17246 h.agree (rest t A B), row17247 h.agree (rest t A B)⟩, ⟨row17251 h.agree (rest t A B), row17254 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17255 h.agree (rest t A B), row17260 h.agree (rest t A B)⟩, ⟨row17261 h.agree (rest t A B), row17265 h.agree (rest t A B)⟩⟩, ⟨⟨row17267 h.agree (rest t A B), row17268 h.agree (rest t A B)⟩, ⟨row17443 h.agree (rest t A B), row17444 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17445 h.agree (rest t A B), row17446 h.agree (rest t A B)⟩, ⟨row17447 h.agree (rest t A B), row17448 h.agree (rest t A B)⟩⟩, ⟨⟨row17449 h.agree (rest t A B), row17451 h.agree (rest t A B)⟩, ⟨row17452 h.agree (rest t A B), row17455 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17457 h.agree (rest t A B), row17459 h.agree (rest t A B)⟩, ⟨row17460 h.agree (rest t A B), row17461 h.agree (rest t A B)⟩⟩, ⟨⟨row17462 h.agree (rest t A B), row17465 h.agree (rest t A B)⟩, ⟨row17469 h.agree (rest t A B), row17477 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17482 h.agree (rest t A B), row17485 h.agree (rest t A B)⟩, ⟨row17487 h.agree (rest t A B), row17488 h.agree (rest t A B)⟩⟩, ⟨⟨row17667 h.agree (rest t A B), row17668 h.agree (rest t A B)⟩, ⟨row17669 h.agree (rest t A B), row17670 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17671 h.agree (rest t A B), row17672 h.agree (rest t A B)⟩, ⟨row17673 h.agree (rest t A B), row17674 h.agree (rest t A B)⟩⟩, ⟨⟨row17675 h.agree (rest t A B), row17676 h.agree (rest t A B)⟩, ⟨row17677 h.agree (rest t A B), row17679 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row17681 h.agree (rest t A B), row17683 h.agree (rest t A B)⟩, ⟨row17684 h.agree (rest t A B), row17685 h.agree (rest t A B)⟩⟩, ⟨⟨row17686 h.agree (rest t A B), row17687 h.agree (rest t A B)⟩, ⟨row17688 h.agree (rest t A B), row17689 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17693 h.agree (rest t A B), row17695 h.agree (rest t A B)⟩, ⟨row17697 h.agree (rest t A B), row17698 h.agree (rest t A B)⟩⟩, ⟨⟨row17699 h.agree (rest t A B), row17701 h.agree (rest t A B)⟩, ⟨row17702 h.agree (rest t A B), row17723 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row17724 h.agree (rest t A B), row17755 h.agree (rest t A B)⟩, ⟨row17821 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row17822 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row17823 h.agree (rest t A B), row17825 h.agree (rest t A B)⟩, ⟨row17827 h.agree (rest t A B), row17828 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row17829 h.agree (rest t A B), row17830 h.agree (rest t A B)⟩, ⟨row17842 h.agree (rest t A B), row17861 h.agree (rest t A B)⟩⟩, ⟨⟨row17862 h.agree (rest t A B), row17943 h.agree (rest t A B)⟩, ⟨row17944 h.agree (rest t A B), row17947 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row17948 h.agree (rest t A B), row17955 h.agree (rest t A B)⟩, ⟨row18117 h.agree (rest t A B), row18118 h.agree (rest t A B)⟩⟩, ⟨⟨row18119 h.agree (rest t A B), row18120 h.agree (rest t A B)⟩, ⟨row18121 h.agree (rest t A B), row18123 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18124 h.agree (rest t A B), row18145 h.agree (rest t A B)⟩, ⟨row18153 h.agree (rest t A B), row18154 h.agree (rest t A B)⟩⟩, ⟨⟨row18235 h.agree (rest t A B), row18236 h.agree (rest t A B)⟩, ⟨row18237 h.agree (rest t A B), row18238 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18247 h.agree (rest t A B), row18417 h.agree (rest t A B)⟩, ⟨row18418 h.agree (rest t A B), row18419 h.agree (rest t A B)⟩⟩, ⟨⟨row18427 h.agree (rest t A B), row18428 h.agree (rest t A B)⟩, ⟨row18429 h.agree (rest t A B), row18431 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18432 h.agree (rest t A B), row18599 h.agree (rest t A B)⟩, ⟨row18600 h.agree (rest t A B), row18601 h.agree (rest t A B)⟩⟩, ⟨⟨row18602 h.agree (rest t A B), row18605 h.agree (rest t A B)⟩, ⟨row18606 h.agree (rest t A B), row18607 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row18608 h.agree (rest t A B), row18609 h.agree (rest t A B)⟩, ⟨row18610 h.agree (rest t A B), row18612 h.agree (rest t A B)⟩⟩, ⟨⟨row18615 h.agree (rest t A B), row18620 h.agree (rest t A B)⟩, ⟨row18625 h.agree (rest t A B), row18630 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row18633 h.agree (rest t A B), row18637 h.agree (rest t A B)⟩, ⟨row18638 h.agree (rest t A B), row18645 h.agree (rest t A B)⟩⟩, ⟨⟨row18655 h.agree (rest t A B), row18825 h.agree (rest t A B)⟩, ⟨row18826 h.agree (rest t A B), row18833 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row18834 h.agree (rest t A B), row18835 h.agree (rest t A B)⟩, ⟨row18997 h.agree (rest t A B), row18999 h.agree (rest t A B)⟩⟩, ⟨⟨row19000 h.agree (rest t A B), row19001 h.agree (rest t A B)⟩, ⟨row19002 h.agree (rest t A B), row19003 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19004 h.agree (rest t A B), row19007 h.agree (rest t A B)⟩, ⟨row19008 h.agree (rest t A B), row19024 h.agree (rest t A B)⟩⟩, ⟨⟨row19033 h.agree (rest t A B), row19034 h.agree (rest t A B)⟩, ⟨row19035 h.agree (rest t A B), row19038 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row19040 h.agree (rest t A B), row19041 h.agree (rest t A B)⟩, ⟨row19053 h.agree (rest t A B), row19207 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row19208 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row19209 h.agree (rest t A B)⟩, ⟨row19210 h.agree (rest t A B), row19216 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19333 h.agree (rest t A B), row19334 h.agree (rest t A B)⟩, ⟨row19335 h.agree (rest t A B), row19336 h.agree (rest t A B)⟩⟩, ⟨⟨row19344 h.agree (rest t A B), row19358 h.agree (rest t A B)⟩, ⟨row19504 h.agree (rest t A B), row19505 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row19506 h.agree (rest t A B), row19508 h.agree (rest t A B)⟩, ⟨row19618 h.agree (rest t A B), row19622 h.agree (rest t A B)⟩⟩, ⟨⟨row19626 h.agree (rest t A B), row19627 h.agree (rest t A B)⟩, ⟨row19628 h.agree (rest t A B), row19629 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row19630 h.agree (rest t A B), row19803 h.agree (rest t A B)⟩, ⟨row19804 h.agree (rest t A B), row19814 h.agree (rest t A B)⟩⟩, ⟨⟨row19819 h.agree (rest t A B), row19820 h.agree (rest t A B)⟩, ⟨row19985 h.agree (rest t A B), row19987 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row19989 h.agree (rest t A B), row19990 h.agree (rest t A B)⟩, ⟨row19992 h.agree (rest t A B), row19993 h.agree (rest t A B)⟩⟩, ⟨⟨row19994 h.agree (rest t A B), row20008 h.agree (rest t A B)⟩, ⟨row20040 h.agree (rest t A B), row20207 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20208 h.agree (rest t A B), row20219 h.agree (rest t A B)⟩, ⟨row20223 h.agree (rest t A B), row20224 h.agree (rest t A B)⟩⟩, ⟨⟨row20383 h.agree (rest t A B), row20390 h.agree (rest t A B)⟩, ⟨row20391 h.agree (rest t A B), row20392 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20440 h.agree (rest t A B), row20593 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row20594 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row20595 h.agree (rest t A B)⟩⟩, ⟨⟨row20596 h.agree (rest t A B), row20597 h.agree (rest t A B)⟩, ⟨row20598 h.agree (rest t A B), row20599 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20600 h.agree (rest t A B), row20601 h.agree (rest t A B)⟩, ⟨row20602 h.agree (rest t A B), row20603 h.agree (rest t A B)⟩⟩, ⟨⟨row20604 h.agree (rest t A B), row20605 h.agree (rest t A B)⟩, ⟨row20606 h.agree (rest t A B), row20614 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row20625 h.agree (rest t A B), row20627 h.agree (rest t A B)⟩, ⟨row20635 h.agree (rest t A B), row20645 h.agree (rest t A B)⟩⟩, ⟨⟨row20717 h.agree (rest t A B), row20718 h.agree (rest t A B)⟩, ⟨row20719 h.agree (rest t A B), row20720 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20721 h.agree (rest t A B), row20722 h.agree (rest t A B)⟩, ⟨row20723 h.agree (rest t A B), row20724 h.agree (rest t A B)⟩⟩, ⟨⟨row20725 h.agree (rest t A B), row20726 h.agree (rest t A B)⟩, ⟨row20729 h.agree (rest t A B), row20730 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row20731 h.agree (rest t A B), row20732 h.agree (rest t A B)⟩, ⟨row20733 h.agree (rest t A B), row20735 h.agree (rest t A B)⟩⟩, ⟨⟨row20736 h.agree (rest t A B), row20747 h.agree (rest t A B)⟩, ⟨row20748 h.agree (rest t A B), row20749 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20750 h.agree (rest t A B), row20762 h.agree (rest t A B)⟩, ⟨row20764 h.agree (rest t A B), row20895 h.agree (rest t A B)⟩⟩, ⟨⟨row20896 h.agree (rest t A B), row20897 h.agree (rest t A B)⟩, ⟨row20898 h.agree (rest t A B), row20899 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row20900 h.agree (rest t A B), row20901 h.agree (rest t A B)⟩, ⟨row20902 h.agree (rest t A B), row20903 h.agree (rest t A B)⟩⟩, ⟨⟨row20904 h.agree (rest t A B), row20905 h.agree (rest t A B)⟩, ⟨row20906 h.agree (rest t A B), row20907 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row20908 h.agree (rest t A B), row20911 h.agree (rest t A B)⟩, ⟨row20912 h.agree (rest t A B), row20966 h.agree (rest t A B)⟩⟩, ⟨⟨row21069 h.agree (rest t A B), row21070 h.agree (rest t A B)⟩, ⟨row21071 h.agree (rest t A B), row21072 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21073 h.agree (rest t A B), row21074 h.agree (rest t A B)⟩, ⟨row21075 h.agree (rest t A B), row21076 h.agree (rest t A B)⟩⟩, ⟨⟨row21077 h.agree (rest t A B), row21078 h.agree (rest t A B)⟩, ⟨row21079 h.agree (rest t A B), row21080 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21086 h.agree (rest t A B), row21088 h.agree (rest t A B)⟩, ⟨row21102 h.agree (rest t A B), row21117 h.agree (rest t A B)⟩⟩, ⟨⟨row21118 h.agree (rest t A B), row21229 h.agree (rest t A B)⟩, ⟨row21230 h.agree (rest t A B), row21231 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21232 h.agree (rest t A B), row21233 h.agree (rest t A B)⟩, ⟨row21234 h.agree (rest t A B), row21235 h.agree (rest t A B)⟩⟩, ⟨⟨row21236 h.agree (rest t A B), row21237 h.agree (rest t A B)⟩, ⟨row21238 h.agree (rest t A B), row21240 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21243 h.agree (rest t A B), row21244 h.agree (rest t A B)⟩, ⟨row21245 h.agree (rest t A B), row21246 h.agree (rest t A B)⟩⟩, ⟨⟨row21247 h.agree (rest t A B), row21248 h.agree (rest t A B)⟩, ⟨row21249 h.agree (rest t A B), row21250 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21251 h.agree (rest t A B), row21252 h.agree (rest t A B)⟩, ⟨row21254 h.agree (rest t A B), row21256 h.agree (rest t A B)⟩⟩, ⟨⟨row21257 h.agree (rest t A B), row21258 h.agree (rest t A B)⟩, ⟨row21259 h.agree (rest t A B), row21261 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21267 h.agree (rest t A B), row21268 h.agree (rest t A B)⟩, ⟨row21415 h.agree (rest t A B), row21416 h.agree (rest t A B)⟩⟩, ⟨⟨row21417 h.agree (rest t A B), row21418 h.agree (rest t A B)⟩, ⟨row21419 h.agree (rest t A B), row21421 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row21422 h.agree (rest t A B), row21423 h.agree (rest t A B)⟩, ⟨row21424 h.agree (rest t A B), row21428 h.agree (rest t A B)⟩⟩, ⟨⟨row21429 h.agree (rest t A B), row21430 h.agree (rest t A B)⟩, ⟨row21435 h.agree (rest t A B), row21436 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21437 h.agree (rest t A B), row21438 h.agree (rest t A B)⟩, ⟨row21442 h.agree (rest t A B), row21448 h.agree (rest t A B)⟩⟩, ⟨⟨row21451 h.agree (rest t A B), row21452 h.agree (rest t A B)⟩, ⟨row21453 h.agree (rest t A B), row21454 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21460 h.agree (rest t A B), row21463 h.agree (rest t A B)⟩, ⟨row21464 h.agree (rest t A B), row21639 h.agree (rest t A B)⟩⟩, ⟨⟨row21640 h.agree (rest t A B), row21641 h.agree (rest t A B)⟩, ⟨row21642 h.agree (rest t A B), row21644 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21645 h.agree (rest t A B), row21646 h.agree (rest t A B)⟩, ⟨row21647 h.agree (rest t A B), row21651 h.agree (rest t A B)⟩⟩, ⟨⟨row21653 h.agree (rest t A B), row21654 h.agree (rest t A B)⟩, ⟨row21658 h.agree (rest t A B), row21660 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row21663 h.agree (rest t A B), row21664 h.agree (rest t A B)⟩, ⟨row21667 h.agree (rest t A B), row21668 h.agree (rest t A B)⟩⟩, ⟨⟨row21670 h.agree (rest t A B), row21672 h.agree (rest t A B)⟩, ⟨row21675 h.agree (rest t A B), row21677 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21678 h.agree (rest t A B), row21683 h.agree (rest t A B)⟩, ⟨row21684 h.agree (rest t A B), row21685 h.agree (rest t A B)⟩⟩, ⟨⟨row21687 h.agree (rest t A B), row21688 h.agree (rest t A B)⟩, ⟨row21708 h.agree (rest t A B), row21863 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row21864 h.agree (rest t A B), row21865 h.agree (rest t A B)⟩, ⟨row21866 h.agree (rest t A B), row21867 h.agree (rest t A B)⟩⟩, ⟨⟨row21868 h.agree (rest t A B), row21869 h.agree (rest t A B)⟩, ⟨row21870 h.agree (rest t A B), row21871 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21873 h.agree (rest t A B), row21874 h.agree (rest t A B)⟩, ⟨row21875 h.agree (rest t A B), row21876 h.agree (rest t A B)⟩⟩, ⟨⟨row21877 h.agree (rest t A B), row21878 h.agree (rest t A B)⟩, ⟨row21881 h.agree (rest t A B), row21882 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row21883 h.agree (rest t A B), row21884 h.agree (rest t A B)⟩, ⟨row21887 h.agree (rest t A B), row21891 h.agree (rest t A B)⟩⟩, ⟨⟨row21893 h.agree (rest t A B), row21894 h.agree (rest t A B)⟩, ⟨row21895 h.agree (rest t A B), row21896 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row21909 h.agree (rest t A B), row21910 h.agree (rest t A B)⟩, ⟨row22017 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row22018 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row22019 h.agree (rest t A B), row22020 h.agree (rest t A B)⟩, ⟨row22021 h.agree (rest t A B), row22022 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22023 h.agree (rest t A B), row22024 h.agree (rest t A B)⟩, ⟨row22027 h.agree (rest t A B), row22028 h.agree (rest t A B)⟩⟩, ⟨⟨row22030 h.agree (rest t A B), row22031 h.agree (rest t A B)⟩, ⟨row22032 h.agree (rest t A B), row22033 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22034 h.agree (rest t A B), row22036 h.agree (rest t A B)⟩, ⟨row22038 h.agree (rest t A B), row22039 h.agree (rest t A B)⟩⟩, ⟨⟨row22041 h.agree (rest t A B), row22042 h.agree (rest t A B)⟩, ⟨row22047 h.agree (rest t A B), row22048 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22061 h.agree (rest t A B), row22062 h.agree (rest t A B)⟩, ⟨row22161 h.agree (rest t A B), row22162 h.agree (rest t A B)⟩⟩, ⟨⟨row22163 h.agree (rest t A B), row22164 h.agree (rest t A B)⟩, ⟨row22165 h.agree (rest t A B), row22166 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22167 h.agree (rest t A B), row22168 h.agree (rest t A B)⟩, ⟨row22170 h.agree (rest t A B), row22173 h.agree (rest t A B)⟩⟩, ⟨⟨row22176 h.agree (rest t A B), row22178 h.agree (rest t A B)⟩, ⟨row22179 h.agree (rest t A B), row22180 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22181 h.agree (rest t A B), row22182 h.agree (rest t A B)⟩, ⟨row22183 h.agree (rest t A B), row22185 h.agree (rest t A B)⟩⟩, ⟨⟨row22186 h.agree (rest t A B), row22187 h.agree (rest t A B)⟩, ⟨row22188 h.agree (rest t A B), row22190 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22193 h.agree (rest t A B), row22195 h.agree (rest t A B)⟩, ⟨row22198 h.agree (rest t A B), row22200 h.agree (rest t A B)⟩⟩, ⟨⟨row22203 h.agree (rest t A B), row22204 h.agree (rest t A B)⟩, ⟨row22351 h.agree (rest t A B), row22352 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row22353 h.agree (rest t A B), row22354 h.agree (rest t A B)⟩, ⟨row22355 h.agree (rest t A B), row22356 h.agree (rest t A B)⟩⟩, ⟨⟨row22357 h.agree (rest t A B), row22358 h.agree (rest t A B)⟩, ⟨row22359 h.agree (rest t A B), row22360 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22362 h.agree (rest t A B), row22365 h.agree (rest t A B)⟩, ⟨row22368 h.agree (rest t A B), row22370 h.agree (rest t A B)⟩⟩, ⟨⟨row22373 h.agree (rest t A B), row22374 h.agree (rest t A B)⟩, ⟨row22383 h.agree (rest t A B), row22384 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22387 h.agree (rest t A B), row22388 h.agree (rest t A B)⟩, ⟨row22391 h.agree (rest t A B), row22392 h.agree (rest t A B)⟩⟩, ⟨⟨row22394 h.agree (rest t A B), row22398 h.agree (rest t A B)⟩, ⟨row22541 h.agree (rest t A B), row22542 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22543 h.agree (rest t A B), row22544 h.agree (rest t A B)⟩, ⟨row22545 h.agree (rest t A B), row22546 h.agree (rest t A B)⟩⟩, ⟨⟨row22547 h.agree (rest t A B), row22548 h.agree (rest t A B)⟩, ⟨row22550 h.agree (rest t A B), row22551 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row22552 h.agree (rest t A B), row22553 h.agree (rest t A B)⟩, ⟨row22554 h.agree (rest t A B), row22555 h.agree (rest t A B)⟩⟩, ⟨⟨row22556 h.agree (rest t A B), row22557 h.agree (rest t A B)⟩, ⟨row22558 h.agree (rest t A B), row22559 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22560 h.agree (rest t A B), row22561 h.agree (rest t A B)⟩, ⟨row22562 h.agree (rest t A B), row22564 h.agree (rest t A B)⟩⟩, ⟨⟨row22565 h.agree (rest t A B), row22566 h.agree (rest t A B)⟩, ⟨row22567 h.agree (rest t A B), row22568 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22569 h.agree (rest t A B), row22570 h.agree (rest t A B)⟩, ⟨row22575 h.agree (rest t A B), row22576 h.agree (rest t A B)⟩⟩, ⟨⟨row22695 h.agree (rest t A B), row22696 h.agree (rest t A B)⟩, ⟨row22698 h.agree (rest t A B), row22701 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22702 h.agree (rest t A B), row22703 h.agree (rest t A B)⟩, ⟨row22704 h.agree (rest t A B), row22705 h.agree (rest t A B)⟩⟩, ⟨⟨row22706 h.agree (rest t A B), row22707 h.agree (rest t A B)⟩, ⟨row22708 h.agree (rest t A B), row22709 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row22710 h.agree (rest t A B), row22872 h.agree (rest t A B)⟩, ⟨row22875 h.agree (rest t A B), row22876 h.agree (rest t A B)⟩⟩, ⟨⟨row22879 h.agree (rest t A B), row22880 h.agree (rest t A B)⟩, ⟨row22881 h.agree (rest t A B), row22882 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row22883 h.agree (rest t A B), row22884 h.agree (rest t A B)⟩, ⟨row22885 h.agree (rest t A B), row22886 h.agree (rest t A B)⟩⟩, ⟨⟨row22887 h.agree (rest t A B), row22888 h.agree (rest t A B)⟩, ⟨row22891 h.agree (rest t A B), row22892 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row22895 h.agree (rest t A B), row22896 h.agree (rest t A B)⟩, ⟨row22943 h.agree (rest t A B), row23078 h.agree (rest t A B)⟩⟩, ⟨⟨row23079 h.agree (rest t A B), row23080 h.agree (rest t A B)⟩, ⟨row23081 h.agree (rest t A B), row23082 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23084 h.agree (rest t A B), row23085 h.agree (rest t A B)⟩, ⟨row23086 h.agree (rest t A B), row23087 h.agree (rest t A B)⟩⟩, ⟨⟨row23088 h.agree (rest t A B), row23089 h.agree (rest t A B)⟩, ⟨row23090 h.agree (rest t A B), row23091 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row23092 h.agree (rest t A B), row23096 h.agree (rest t A B)⟩, ⟨row23097 h.agree (rest t A B), row23098 h.agree (rest t A B)⟩⟩, ⟨⟨row23101 h.agree (rest t A B), row23102 h.agree (rest t A B)⟩, ⟨row23103 h.agree (rest t A B), row23104 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23120 h.agree (rest t A B), row23131 h.agree (rest t A B)⟩, ⟨row23155 h.agree (rest t A B), row23287 h.agree (rest t A B)⟩⟩, ⟨⟨row23288 h.agree (rest t A B), row23290 h.agree (rest t A B)⟩, ⟨row23291 h.agree (rest t A B), row23292 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row23293 h.agree (rest t A B), row23294 h.agree (rest t A B)⟩, ⟨row23295 h.agree (rest t A B), row23296 h.agree (rest t A B)⟩⟩, ⟨⟨row23297 h.agree (rest t A B), row23298 h.agree (rest t A B)⟩, ⟨row23299 h.agree (rest t A B), row23300 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23317 h.agree (rest t A B), row23320 h.agree (rest t A B)⟩, ⟨row23329 h.agree (rest t A B), row23331 h.agree (rest t A B)⟩⟩, ⟨⟨row23421 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row23422 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row23423 h.agree (rest t A B), row23424 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row23426 h.agree (rest t A B), row23541 h.agree (rest t A B)⟩, ⟨row23542 h.agree (rest t A B), row23548 h.agree (rest t A B)⟩⟩, ⟨⟨row23550 h.agree (rest t A B), row23552 h.agree (rest t A B)⟩, ⟨row23717 h.agree (rest t A B), row23718 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row23722 h.agree (rest t A B), row23832 h.agree (rest t A B)⟩, ⟨row23837 h.agree (rest t A B), row23838 h.agree (rest t A B)⟩⟩, ⟨⟨row23840 h.agree (rest t A B), row23844 h.agree (rest t A B)⟩, ⟨row23872 h.agree (rest t A B), row24020 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24031 h.agree (rest t A B), row24032 h.agree (rest t A B)⟩, ⟨row24034 h.agree (rest t A B), row24036 h.agree (rest t A B)⟩⟩, ⟨⟨row24202 h.agree (rest t A B), row24208 h.agree (rest t A B)⟩, ⟨row24211 h.agree (rest t A B), row24236 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24420 h.agree (rest t A B), row24423 h.agree (rest t A B)⟩, ⟨row24424 h.agree (rest t A B), row24434 h.agree (rest t A B)⟩⟩, ⟨⟨row24436 h.agree (rest t A B), row24438 h.agree (rest t A B)⟩, ⟨row24444 h.agree (rest t A B), row24598 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row24599 h.agree (rest t A B), row24604 h.agree (rest t A B)⟩, ⟨row24606 h.agree (rest t A B), row24638 h.agree (rest t A B)⟩⟩, ⟨⟨row24807 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row24808 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row24811 h.agree (rest t A B), row24812 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24813 h.agree (rest t A B), row24814 h.agree (rest t A B)⟩, ⟨row24815 h.agree (rest t A B), row24816 h.agree (rest t A B)⟩⟩, ⟨⟨row24817 h.agree (rest t A B), row24818 h.agree (rest t A B)⟩, ⟨row24821 h.agree (rest t A B), row24822 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row24850 h.agree (rest t A B), row24859 h.agree (rest t A B)⟩, ⟨row24931 h.agree (rest t A B), row24932 h.agree (rest t A B)⟩⟩, ⟨⟨row24933 h.agree (rest t A B), row24934 h.agree (rest t A B)⟩, ⟨row24935 h.agree (rest t A B), row24936 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row24937 h.agree (rest t A B), row24938 h.agree (rest t A B)⟩, ⟨row24939 h.agree (rest t A B), row24943 h.agree (rest t A B)⟩⟩, ⟨⟨row24944 h.agree (rest t A B), row24945 h.agree (rest t A B)⟩, ⟨row24946 h.agree (rest t A B), row24947 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row24949 h.agree (rest t A B), row24950 h.agree (rest t A B)⟩, ⟨row24979 h.agree (rest t A B), row24980 h.agree (rest t A B)⟩⟩, ⟨⟨row25109 h.agree (rest t A B), row25110 h.agree (rest t A B)⟩, ⟨row25111 h.agree (rest t A B), row25112 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25113 h.agree (rest t A B), row25114 h.agree (rest t A B)⟩, ⟨row25115 h.agree (rest t A B), row25116 h.agree (rest t A B)⟩⟩, ⟨⟨row25117 h.agree (rest t A B), row25118 h.agree (rest t A B)⟩, ⟨row25119 h.agree (rest t A B), row25120 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25121 h.agree (rest t A B), row25122 h.agree (rest t A B)⟩, ⟨row25123 h.agree (rest t A B), row25124 h.agree (rest t A B)⟩⟩, ⟨⟨row25138 h.agree (rest t A B), row25144 h.agree (rest t A B)⟩, ⟨row25179 h.agree (rest t A B), row25283 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25284 h.agree (rest t A B), row25285 h.agree (rest t A B)⟩, ⟨row25286 h.agree (rest t A B), row25287 h.agree (rest t A B)⟩⟩, ⟨⟨row25288 h.agree (rest t A B), row25289 h.agree (rest t A B)⟩, ⟨row25290 h.agree (rest t A B), row25291 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25292 h.agree (rest t A B), row25293 h.agree (rest t A B)⟩, ⟨row25294 h.agree (rest t A B), row25298 h.agree (rest t A B)⟩⟩, ⟨⟨row25302 h.agree (rest t A B), row25308 h.agree (rest t A B)⟩, ⟨row25443 h.agree (rest t A B), row25444 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25445 h.agree (rest t A B), row25446 h.agree (rest t A B)⟩, ⟨row25447 h.agree (rest t A B), row25448 h.agree (rest t A B)⟩⟩, ⟨⟨row25450 h.agree (rest t A B), row25451 h.agree (rest t A B)⟩, ⟨row25453 h.agree (rest t A B), row25454 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25457 h.agree (rest t A B), row25459 h.agree (rest t A B)⟩, ⟨row25461 h.agree (rest t A B), row25462 h.agree (rest t A B)⟩⟩, ⟨⟨row25465 h.agree (rest t A B), row25466 h.agree (rest t A B)⟩, ⟨row25467 h.agree (rest t A B), row25469 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25470 h.agree (rest t A B), row25472 h.agree (rest t A B)⟩, ⟨row25473 h.agree (rest t A B), row25474 h.agree (rest t A B)⟩⟩, ⟨⟨row25475 h.agree (rest t A B), row25476 h.agree (rest t A B)⟩, ⟨row25479 h.agree (rest t A B), row25480 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row25486 h.agree (rest t A B), row25556 h.agree (rest t A B)⟩, ⟨row25629 h.agree (rest t A B), row25630 h.agree (rest t A B)⟩⟩, ⟨⟨row25631 h.agree (rest t A B), row25632 h.agree (rest t A B)⟩, ⟨row25633 h.agree (rest t A B), row25634 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25635 h.agree (rest t A B), row25636 h.agree (rest t A B)⟩, ⟨row25637 h.agree (rest t A B), row25640 h.agree (rest t A B)⟩⟩, ⟨⟨row25646 h.agree (rest t A B), row25647 h.agree (rest t A B)⟩, ⟨row25648 h.agree (rest t A B), row25650 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25651 h.agree (rest t A B), row25652 h.agree (rest t A B)⟩, ⟨row25653 h.agree (rest t A B), row25657 h.agree (rest t A B)⟩⟩, ⟨⟨row25661 h.agree (rest t A B), row25662 h.agree (rest t A B)⟩, ⟨row25665 h.agree (rest t A B), row25670 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25673 h.agree (rest t A B), row25674 h.agree (rest t A B)⟩, ⟨row25677 h.agree (rest t A B), row25678 h.agree (rest t A B)⟩⟩, ⟨⟨row25682 h.agree (rest t A B), row25853 h.agree (rest t A B)⟩, ⟨row25854 h.agree (rest t A B), row25855 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row25856 h.agree (rest t A B), row25857 h.agree (rest t A B)⟩, ⟨row25859 h.agree (rest t A B), row25860 h.agree (rest t A B)⟩⟩, ⟨⟨row25861 h.agree (rest t A B), row25865 h.agree (rest t A B)⟩, ⟨row25869 h.agree (rest t A B), row25870 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25875 h.agree (rest t A B), row25877 h.agree (rest t A B)⟩, ⟨row25881 h.agree (rest t A B), row25883 h.agree (rest t A B)⟩⟩, ⟨⟨row25884 h.agree (rest t A B), row25885 h.agree (rest t A B)⟩, ⟨row25886 h.agree (rest t A B), row25887 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row25888 h.agree (rest t A B), row25893 h.agree (rest t A B)⟩, ⟨row25895 h.agree (rest t A B), row25896 h.agree (rest t A B)⟩⟩, ⟨⟨row25897 h.agree (rest t A B), row25898 h.agree (rest t A B)⟩, ⟨row25899 h.agree (rest t A B), row25900 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row25901 h.agree (rest t A B), row26077 h.agree (rest t A B)⟩, ⟨row26078 h.agree (rest t A B), row26079 h.agree (rest t A B)⟩⟩, ⟨⟨row26080 h.agree (rest t A B), row26081 h.agree (rest t A B)⟩, ⟨row26082 h.agree (rest t A B), row26084 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row26087 h.agree (rest t A B), row26089 h.agree (rest t A B)⟩, ⟨row26090 h.agree (rest t A B), row26092 h.agree (rest t A B)⟩⟩, ⟨⟨row26105 h.agree (rest t A B), row26106 h.agree (rest t A B)⟩, ⟨row26107 h.agree (rest t A B), row26109 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26123 h.agree (rest t A B), row26231 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row26232 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row26233 h.agree (rest t A B)⟩⟩, ⟨⟨row26234 h.agree (rest t A B), row26235 h.agree (rest t A B)⟩, ⟨row26236 h.agree (rest t A B), row26237 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26238 h.agree (rest t A B), row26239 h.agree (rest t A B)⟩, ⟨row26240 h.agree (rest t A B), row26242 h.agree (rest t A B)⟩⟩, ⟨⟨row26243 h.agree (rest t A B), row26244 h.agree (rest t A B)⟩, ⟨row26245 h.agree (rest t A B), row26246 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26247 h.agree (rest t A B), row26248 h.agree (rest t A B)⟩, ⟨row26251 h.agree (rest t A B), row26252 h.agree (rest t A B)⟩⟩, ⟨⟨row26253 h.agree (rest t A B), row26257 h.agree (rest t A B)⟩, ⟨row26258 h.agree (rest t A B), row26259 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26260 h.agree (rest t A B), row26261 h.agree (rest t A B)⟩, ⟨row26262 h.agree (rest t A B), row26275 h.agree (rest t A B)⟩⟩, ⟨⟨row26276 h.agree (rest t A B), row26375 h.agree (rest t A B)⟩, ⟨row26376 h.agree (rest t A B), row26377 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26378 h.agree (rest t A B), row26381 h.agree (rest t A B)⟩, ⟨row26382 h.agree (rest t A B), row26383 h.agree (rest t A B)⟩⟩, ⟨⟨row26384 h.agree (rest t A B), row26385 h.agree (rest t A B)⟩, ⟨row26386 h.agree (rest t A B), row26387 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26390 h.agree (rest t A B), row26393 h.agree (rest t A B)⟩, ⟨row26394 h.agree (rest t A B), row26396 h.agree (rest t A B)⟩⟩, ⟨⟨row26397 h.agree (rest t A B), row26398 h.agree (rest t A B)⟩, ⟨row26400 h.agree (rest t A B), row26401 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26402 h.agree (rest t A B), row26404 h.agree (rest t A B)⟩, ⟨row26405 h.agree (rest t A B), row26406 h.agree (rest t A B)⟩⟩, ⟨⟨row26409 h.agree (rest t A B), row26412 h.agree (rest t A B)⟩, ⟨row26414 h.agree (rest t A B), row26416 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row26418 h.agree (rest t A B), row26565 h.agree (rest t A B)⟩, ⟨row26566 h.agree (rest t A B), row26567 h.agree (rest t A B)⟩⟩, ⟨⟨row26568 h.agree (rest t A B), row26569 h.agree (rest t A B)⟩, ⟨row26570 h.agree (rest t A B), row26571 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26572 h.agree (rest t A B), row26573 h.agree (rest t A B)⟩, ⟨row26574 h.agree (rest t A B), row26576 h.agree (rest t A B)⟩⟩, ⟨⟨row26577 h.agree (rest t A B), row26578 h.agree (rest t A B)⟩, ⟨row26579 h.agree (rest t A B), row26581 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26582 h.agree (rest t A B), row26583 h.agree (rest t A B)⟩, ⟨row26584 h.agree (rest t A B), row26585 h.agree (rest t A B)⟩⟩, ⟨⟨row26586 h.agree (rest t A B), row26587 h.agree (rest t A B)⟩, ⟨row26588 h.agree (rest t A B), row26589 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26591 h.agree (rest t A B), row26592 h.agree (rest t A B)⟩, ⟨row26593 h.agree (rest t A B), row26594 h.agree (rest t A B)⟩⟩, ⟨⟨row26596 h.agree (rest t A B), row26597 h.agree (rest t A B)⟩, ⟨row26598 h.agree (rest t A B), row26599 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row26602 h.agree (rest t A B), row26607 h.agree (rest t A B)⟩, ⟨row26608 h.agree (rest t A B), row26611 h.agree (rest t A B)⟩⟩, ⟨⟨row26612 h.agree (rest t A B), row26613 h.agree (rest t A B)⟩, ⟨row26755 h.agree (rest t A B), row26756 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26757 h.agree (rest t A B), row26758 h.agree (rest t A B)⟩, ⟨row26760 h.agree (rest t A B), row26761 h.agree (rest t A B)⟩⟩, ⟨⟨row26762 h.agree (rest t A B), row26763 h.agree (rest t A B)⟩, ⟨row26764 h.agree (rest t A B), row26765 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26766 h.agree (rest t A B), row26767 h.agree (rest t A B)⟩, ⟨row26768 h.agree (rest t A B), row26769 h.agree (rest t A B)⟩⟩, ⟨⟨row26770 h.agree (rest t A B), row26771 h.agree (rest t A B)⟩, ⟨row26772 h.agree (rest t A B), row26774 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26776 h.agree (rest t A B), row26777 h.agree (rest t A B)⟩, ⟨row26779 h.agree (rest t A B), row26780 h.agree (rest t A B)⟩⟩, ⟨⟨row26781 h.agree (rest t A B), row26783 h.agree (rest t A B)⟩, ⟨row26784 h.agree (rest t A B), row26787 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row26788 h.agree (rest t A B), row26794 h.agree (rest t A B)⟩, ⟨row26909 h.agree (rest t A B), row26910 h.agree (rest t A B)⟩⟩, ⟨⟨row26911 h.agree (rest t A B), row26912 h.agree (rest t A B)⟩, ⟨row26913 h.agree (rest t A B), row26914 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row26915 h.agree (rest t A B), row26916 h.agree (rest t A B)⟩, ⟨row26917 h.agree (rest t A B), row26918 h.agree (rest t A B)⟩⟩, ⟨⟨row26919 h.agree (rest t A B), row26920 h.agree (rest t A B)⟩, ⟨row26921 h.agree (rest t A B), row26922 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row26923 h.agree (rest t A B), row26934 h.agree (rest t A B)⟩, ⟨row26944 h.agree (rest t A B), row26956 h.agree (rest t A B)⟩⟩, ⟨⟨row26963 h.agree (rest t A B), row27083 h.agree (rest t A B)⟩, ⟨row27089 h.agree (rest t A B), row27090 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27092 h.agree (rest t A B), row27093 h.agree (rest t A B)⟩, ⟨row27094 h.agree (rest t A B), row27095 h.agree (rest t A B)⟩⟩, ⟨⟨row27096 h.agree (rest t A B), row27098 h.agree (rest t A B)⟩, ⟨row27099 h.agree (rest t A B), row27100 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27101 h.agree (rest t A B), row27102 h.agree (rest t A B)⟩, ⟨row27103 h.agree (rest t A B), row27104 h.agree (rest t A B)⟩⟩, ⟨⟨row27120 h.agree (rest t A B), row27121 h.agree (rest t A B)⟩, ⟨row27150 h.agree (rest t A B), row27152 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27158 h.agree (rest t A B), row27291 h.agree (rest t A B)⟩, ⟨row27292 h.agree (rest t A B), row27293 h.agree (rest t A B)⟩⟩, ⟨⟨row27294 h.agree (rest t A B), row27295 h.agree (rest t A B)⟩, ⟨row27296 h.agree (rest t A B), row27298 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27299 h.agree (rest t A B), row27301 h.agree (rest t A B)⟩, ⟨row27302 h.agree (rest t A B), row27303 h.agree (rest t A B)⟩⟩, ⟨⟨row27304 h.agree (rest t A B), row27306 h.agree (rest t A B)⟩, ⟨row27309 h.agree (rest t A B), row27310 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27311 h.agree (rest t A B), row27315 h.agree (rest t A B)⟩, ⟨row27316 h.agree (rest t A B), row27318 h.agree (rest t A B)⟩⟩, ⟨⟨row27320 h.agree (rest t A B), row27500 h.agree (rest t A B)⟩, ⟨row27501 h.agree (rest t A B), row27502 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row27505 h.agree (rest t A B), row27506 h.agree (rest t A B)⟩, ⟨row27507 h.agree (rest t A B), row27508 h.agree (rest t A B)⟩⟩, ⟨⟨row27509 h.agree (rest t A B), row27510 h.agree (rest t A B)⟩, ⟨row27511 h.agree (rest t A B), row27512 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27515 h.agree (rest t A B), row27516 h.agree (rest t A B)⟩, ⟨row27524 h.agree (rest t A B), row27532 h.agree (rest t A B)⟩⟩, ⟨⟨row27535 h.agree (rest t A B), row27536 h.agree (rest t A B)⟩, ⟨row27537 h.agree (rest t A B), row27543 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27544 h.agree (rest t A B), row27545 h.agree (rest t A B)⟩, ⟨row27635 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row27636 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row27637 h.agree (rest t A B), row27638 h.agree (rest t A B)⟩, ⟨row27641 h.agree (rest t A B), row27642 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27643 h.agree (rest t A B), row27644 h.agree (rest t A B)⟩, ⟨row27647 h.agree (rest t A B), row27649 h.agree (rest t A B)⟩⟩, ⟨⟨row27650 h.agree (rest t A B), row27655 h.agree (rest t A B)⟩, ⟨row27763 h.agree (rest t A B), row27764 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row27765 h.agree (rest t A B), row27767 h.agree (rest t A B)⟩, ⟨row27768 h.agree (rest t A B), row27769 h.agree (rest t A B)⟩⟩, ⟨⟨row27770 h.agree (rest t A B), row27775 h.agree (rest t A B)⟩, ⟨row27777 h.agree (rest t A B), row27795 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row27936 h.agree (rest t A B), row27939 h.agree (rest t A B)⟩, ⟨row27940 h.agree (rest t A B), row27942 h.agree (rest t A B)⟩⟩, ⟨⟨row27943 h.agree (rest t A B), row27944 h.agree (rest t A B)⟩, ⟨row27945 h.agree (rest t A B), row27949 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row27951 h.agree (rest t A B), row28113 h.agree (rest t A B)⟩, ⟨row28114 h.agree (rest t A B), row28115 h.agree (rest t A B)⟩⟩, ⟨⟨row28117 h.agree (rest t A B), row28118 h.agree (rest t A B)⟩, ⟨row28119 h.agree (rest t A B), row28120 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28121 h.agree (rest t A B), row28122 h.agree (rest t A B)⟩, ⟨row28271 h.agree (rest t A B), row28272 h.agree (rest t A B)⟩⟩, ⟨⟨row28273 h.agree (rest t A B), row28274 h.agree (rest t A B)⟩, ⟨row28275 h.agree (rest t A B), row28284 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row28287 h.agree (rest t A B), row28298 h.agree (rest t A B)⟩, ⟨row28303 h.agree (rest t A B), row28306 h.agree (rest t A B)⟩⟩, ⟨⟨row28457 h.agree (rest t A B), row28458 h.agree (rest t A B)⟩, ⟨row28459 h.agree (rest t A B), row28460 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28461 h.agree (rest t A B), row28462 h.agree (rest t A B)⟩, ⟨row28467 h.agree (rest t A B), row28469 h.agree (rest t A B)⟩⟩, ⟨⟨row28472 h.agree (rest t A B), row28479 h.agree (rest t A B)⟩, ⟨row28480 h.agree (rest t A B), row28481 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28485 h.agree (rest t A B), row28501 h.agree (rest t A B)⟩, ⟨row28505 h.agree (rest t A B), row28514 h.agree (rest t A B)⟩⟩, ⟨⟨row28681 h.agree (rest t A B), row28682 h.agree (rest t A B)⟩, ⟨row28683 h.agree (rest t A B), row28684 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28685 h.agree (rest t A B), row28686 h.agree (rest t A B)⟩, ⟨row28687 h.agree (rest t A B), row28689 h.agree (rest t A B)⟩⟩, ⟨⟨row28691 h.agree (rest t A B), row28695 h.agree (rest t A B)⟩, ⟨row28697 h.agree (rest t A B), row28702 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row28705 h.agree (rest t A B), row28707 h.agree (rest t A B)⟩, ⟨row28725 h.agree (rest t A B), row28726 h.agree (rest t A B)⟩⟩, ⟨⟨row28905 h.agree (rest t A B), row28906 h.agree (rest t A B)⟩, ⟨row28907 h.agree (rest t A B), row28908 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row28911 h.agree (rest t A B), row28912 h.agree (rest t A B)⟩, ⟨row28913 h.agree (rest t A B), row28920 h.agree (rest t A B)⟩⟩, ⟨⟨row28923 h.agree (rest t A B), row28924 h.agree (rest t A B)⟩, ⟨row28926 h.agree (rest t A B), row28928 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row28932 h.agree (rest t A B), row28935 h.agree (rest t A B)⟩, ⟨row28951 h.agree (rest t A B), row28952 h.agree (rest t A B)⟩⟩, ⟨⟨row28994 h.agree (rest t A B), row29059 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row29060 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row29061 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29062 h.agree (rest t A B), row29063 h.agree (rest t A B)⟩, ⟨row29064 h.agree (rest t A B), row29065 h.agree (rest t A B)⟩⟩, ⟨⟨row29066 h.agree (rest t A B), row29068 h.agree (rest t A B)⟩, ⟨row29069 h.agree (rest t A B), row29071 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row29072 h.agree (rest t A B), row29074 h.agree (rest t A B)⟩, ⟨row29075 h.agree (rest t A B), row29076 h.agree (rest t A B)⟩⟩, ⟨⟨row29077 h.agree (rest t A B), row29078 h.agree (rest t A B)⟩, ⟨row29080 h.agree (rest t A B), row29081 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29082 h.agree (rest t A B), row29083 h.agree (rest t A B)⟩, ⟨row29084 h.agree (rest t A B), row29086 h.agree (rest t A B)⟩⟩, ⟨⟨row29087 h.agree (rest t A B), row29088 h.agree (rest t A B)⟩, ⟨row29089 h.agree (rest t A B), row29090 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29103 h.agree (rest t A B), row29104 h.agree (rest t A B)⟩, ⟨row29203 h.agree (rest t A B), row29204 h.agree (rest t A B)⟩⟩, ⟨⟨row29205 h.agree (rest t A B), row29206 h.agree (rest t A B)⟩, ⟨row29207 h.agree (rest t A B), row29208 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29210 h.agree (rest t A B), row29211 h.agree (rest t A B)⟩, ⟨row29212 h.agree (rest t A B), row29213 h.agree (rest t A B)⟩⟩, ⟨⟨row29214 h.agree (rest t A B), row29217 h.agree (rest t A B)⟩, ⟨row29218 h.agree (rest t A B), row29220 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29222 h.agree (rest t A B), row29224 h.agree (rest t A B)⟩, ⟨row29229 h.agree (rest t A B), row29230 h.agree (rest t A B)⟩⟩, ⟨⟨row29231 h.agree (rest t A B), row29232 h.agree (rest t A B)⟩, ⟨row29237 h.agree (rest t A B), row29241 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29244 h.agree (rest t A B), row29245 h.agree (rest t A B)⟩, ⟨row29266 h.agree (rest t A B), row29393 h.agree (rest t A B)⟩⟩, ⟨⟨row29394 h.agree (rest t A B), row29395 h.agree (rest t A B)⟩, ⟨row29396 h.agree (rest t A B), row29397 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29398 h.agree (rest t A B), row29399 h.agree (rest t A B)⟩, ⟨row29400 h.agree (rest t A B), row29404 h.agree (rest t A B)⟩⟩, ⟨⟨row29405 h.agree (rest t A B), row29406 h.agree (rest t A B)⟩, ⟨row29407 h.agree (rest t A B), row29408 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29409 h.agree (rest t A B), row29410 h.agree (rest t A B)⟩, ⟨row29417 h.agree (rest t A B), row29419 h.agree (rest t A B)⟩⟩, ⟨⟨row29424 h.agree (rest t A B), row29426 h.agree (rest t A B)⟩, ⟨row29428 h.agree (rest t A B), row29431 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨row29442 h.agree (rest t A B), row29444 h.agree (rest t A B)⟩, ⟨row29583 h.agree (rest t A B), row29584 h.agree (rest t A B)⟩⟩, ⟨⟨row29585 h.agree (rest t A B), row29586 h.agree (rest t A B)⟩, ⟨row29587 h.agree (rest t A B), row29588 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29590 h.agree (rest t A B), row29591 h.agree (rest t A B)⟩, ⟨row29592 h.agree (rest t A B), row29596 h.agree (rest t A B)⟩⟩, ⟨⟨row29597 h.agree (rest t A B), row29598 h.agree (rest t A B)⟩, ⟨row29600 h.agree (rest t A B), row29601 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29602 h.agree (rest t A B), row29603 h.agree (rest t A B)⟩, ⟨row29606 h.agree (rest t A B), row29607 h.agree (rest t A B)⟩⟩, ⟨⟨row29608 h.agree (rest t A B), row29609 h.agree (rest t A B)⟩, ⟨row29613 h.agree (rest t A B), row29614 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29618 h.agree (rest t A B), row29620 h.agree (rest t A B)⟩, ⟨row29665 h.agree (rest t A B), row29737 h.agree (rest t A B)⟩⟩, ⟨⟨row29743 h.agree (rest t A B), row29744 h.agree (rest t A B)⟩, ⟨row29745 h.agree (rest t A B), row29746 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row29747 h.agree (rest t A B), row29748 h.agree (rest t A B)⟩, ⟨row29749 h.agree (rest t A B), row29750 h.agree (rest t A B)⟩⟩, ⟨⟨row29751 h.agree (rest t A B), row29752 h.agree (rest t A B)⟩, ⟨row29762 h.agree (rest t A B), row29772 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29784 h.agree (rest t A B), row29790 h.agree (rest t A B)⟩, ⟨row29912 h.agree (rest t A B), row29913 h.agree (rest t A B)⟩⟩, ⟨⟨row29914 h.agree (rest t A B), row29917 h.agree (rest t A B)⟩, ⟨row29918 h.agree (rest t A B), row29919 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row29920 h.agree (rest t A B), row29921 h.agree (rest t A B)⟩, ⟨row29922 h.agree (rest t A B), row29923 h.agree (rest t A B)⟩⟩, ⟨⟨row29924 h.agree (rest t A B), row29925 h.agree (rest t A B)⟩, ⟨row29926 h.agree (rest t A B), row29927 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row29928 h.agree (rest t A B), row29929 h.agree (rest t A B)⟩, ⟨row29931 h.agree (rest t A B), row29932 h.agree (rest t A B)⟩⟩, ⟨⟨row29933 h.agree (rest t A B), row29978 h.agree (rest t A B)⟩, ⟨row29980 h.agree (rest t A B), row29995 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row29996 h.agree (rest t A B), row30119 h.agree (rest t A B)⟩, ⟨row30120 h.agree (rest t A B), row30122 h.agree (rest t A B)⟩⟩, ⟨⟨row30129 h.agree (rest t A B), row30130 h.agree (rest t A B)⟩, ⟨row30132 h.agree (rest t A B), row30133 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30134 h.agree (rest t A B), row30135 h.agree (rest t A B)⟩, ⟨row30136 h.agree (rest t A B), row30137 h.agree (rest t A B)⟩⟩, ⟨⟨row30138 h.agree (rest t A B), row30139 h.agree (rest t A B)⟩, ⟨row30140 h.agree (rest t A B), row30186 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row30198 h.agree (rest t A B), row30204 h.agree (rest t A B)⟩, ⟨row30327 h.agree (rest t A B), row30328 h.agree (rest t A B)⟩⟩, ⟨⟨row30329 h.agree (rest t A B), row30330 h.agree (rest t A B)⟩, ⟨row30331 h.agree (rest t A B), row30332 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row30333 h.agree (rest t A B), row30334 h.agree (rest t A B)⟩, ⟨row30335 h.agree (rest t A B), row30336 h.agree (rest t A B)⟩⟩, ⟨⟨row30337 h.agree (rest t A B), row30338 h.agree (rest t A B)⟩, ⟨row30341 h.agree (rest t A B), row30342 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row30343 h.agree (rest t A B), row30344 h.agree (rest t A B)⟩, ⟨row30348 h.agree (rest t A B), row30349 h.agree (rest t A B)⟩⟩, ⟨⟨row30374 h.agree (rest t A B), row30463 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row30464 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row31704 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row31706 h.agree (rest t A B), row31707 h.agree (rest t A B)⟩, ⟨row31708 h.agree (rest t A B), row31714 h.agree (rest t A B)⟩⟩, ⟨⟨row31828 h.agree (rest t A B), row31830 h.agree (rest t A B)⟩, ⟨row31831 h.agree (rest t A B), row31832 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row31834 h.agree (rest t A B), row31835 h.agree (rest t A B)⟩, ⟨row31840 h.agree (rest t A B), row31950 h.agree (rest t A B)⟩⟩, ⟨⟨row31953 h.agree (rest t A B), row31955 h.agree (rest t A B)⟩, ⟨row31956 h.agree (rest t A B), row32119 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32121 h.agree (rest t A B), row32123 h.agree (rest t A B)⟩, ⟨row32124 h.agree (rest t A B), row32164 h.agree (rest t A B)⟩⟩, ⟨⟨row32295 h.agree (rest t A B), row32297 h.agree (rest t A B)⟩, ⟨row32299 h.agree (rest t A B), row32300 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row32301 h.agree (rest t A B), row32339 h.agree (rest t A B)⟩, ⟨row32342 h.agree (rest t A B), row32488 h.agree (rest t A B)⟩⟩, ⟨⟨row32493 h.agree (rest t A B), row32494 h.agree (rest t A B)⟩, ⟨row32495 h.agree (rest t A B), row32497 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32536 h.agree (rest t A B), row32682 h.agree (rest t A B)⟩, ⟨row32684 h.agree (rest t A B), row32688 h.agree (rest t A B)⟩⟩, ⟨⟨row32692 h.agree (rest t A B), row32694 h.agree (rest t A B)⟩, ⟨row32695 h.agree (rest t A B), row32696 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row32697 h.agree (rest t A B), row32698 h.agree (rest t A B)⟩, ⟨row32706 h.agree (rest t A B), row32898 h.agree (rest t A B)⟩⟩, ⟨⟨row32902 h.agree (rest t A B), row32904 h.agree (rest t A B)⟩, ⟨row32905 h.agree (rest t A B), row32906 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row32912 h.agree (rest t A B), row32915 h.agree (rest t A B)⟩, ⟨row33075 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row33076 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩, ⟨⟨row33083 h.agree (rest t A B), row33087 h.agree (rest t A B)⟩, ⟨row33090 h.agree (rest t A B), row33093 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row33201 h.agree (rest t A B), row33209 h.agree (rest t A B)⟩, ⟨row33216 h.agree (rest t A B), row33327 h.agree (rest t A B)⟩⟩, ⟨⟨row33329 h.agree (rest t A B), row33335 h.agree (rest t A B)⟩, ⟨row33345 h.agree (rest t A B), row33347 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row33354 h.agree (rest t A B), row33519 h.agree (rest t A B)⟩, ⟨row33521 h.agree (rest t A B), row33525 h.agree (rest t A B)⟩⟩, ⟨⟨row33527 h.agree (rest t A B), row33548 h.agree (rest t A B)⟩, ⟨row33565 h.agree (rest t A B), row33717 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row33718 h.agree (rest t A B), row33883 h.agree (rest t A B)⟩, ⟨row33884 h.agree (rest t A B), row34068 h.agree (rest t A B)⟩⟩, ⟨⟨row34081 h.agree (rest t A B), row34274 h.agree (rest t A B)⟩, ⟨row34287 h.agree (rest t A B), row34451 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row34452 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row34460 h.agree (rest t A B)⟩, ⟨row34461 h.agree (rest t A B), row34470 h.agree (rest t A B)⟩⟩, ⟨⟨row34581 h.agree (rest t A B), row34584 h.agree (rest t A B)⟩, ⟨row34588 h.agree (rest t A B), row34701 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row34702 h.agree (rest t A B), row34707 h.agree (rest t A B)⟩, ⟨row34708 h.agree (rest t A B), row34871 h.agree (rest t A B)⟩⟩, ⟨⟨row34872 h.agree (rest t A B), row34873 h.agree (rest t A B)⟩, ⟨row34874 h.agree (rest t A B), row35045 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row35047 h.agree (rest t A B), row35052 h.agree (rest t A B)⟩, ⟨row35092 h.agree (rest t A B), row35239 h.agree (rest t A B)⟩⟩, ⟨⟨row35246 h.agree (rest t A B), row35247 h.agree (rest t A B)⟩, ⟨row35267 h.agree (rest t A B), row35288 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row35443 h.agree (rest t A B), row35448 h.agree (rest t A B)⟩, ⟨row35450 h.agree (rest t A B), row35453 h.agree (rest t A B)⟩⟩, ⟨⟨row35658 h.agree (rest t A B), row35659 h.agree (rest t A B)⟩, ⟨row35665 h.agree (rest t A B), row35827 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row35828 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row37207 h.agree (rest t A B)⟩, ⟨row37208 h.agree (rest t A B), row37210 h.agree (rest t A B)⟩⟩, ⟨⟨row37211 h.agree (rest t A B), row37212 h.agree (rest t A B)⟩, ⟨row37213 h.agree (rest t A B), row37214 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row37215 h.agree (rest t A B), row37216 h.agree (rest t A B)⟩, ⟨row37217 h.agree (rest t A B), row37218 h.agree (rest t A B)⟩⟩, ⟨⟨row37219 h.agree (rest t A B), row37220 h.agree (rest t A B)⟩, ⟨row37244 h.agree (rest t A B), row37332 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37335 h.agree (rest t A B), row37336 h.agree (rest t A B)⟩, ⟨row37339 h.agree (rest t A B), row37340 h.agree (rest t A B)⟩⟩, ⟨⟨row37341 h.agree (rest t A B), row37342 h.agree (rest t A B)⟩, ⟨row37343 h.agree (rest t A B), row37344 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row37346 h.agree (rest t A B), row37347 h.agree (rest t A B)⟩, ⟨row37348 h.agree (rest t A B), row37349 h.agree (rest t A B)⟩⟩, ⟨⟨row37350 h.agree (rest t A B), row37353 h.agree (rest t A B)⟩, ⟨row37354 h.agree (rest t A B), row37383 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37384 h.agree (rest t A B), row37385 h.agree (rest t A B)⟩, ⟨row37529 h.agree (rest t A B), row37530 h.agree (rest t A B)⟩⟩, ⟨⟨row37531 h.agree (rest t A B), row37532 h.agree (rest t A B)⟩, ⟨row37533 h.agree (rest t A B), row37534 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨row37536 h.agree (rest t A B), row37537 h.agree (rest t A B)⟩, ⟨row37538 h.agree (rest t A B), row37539 h.agree (rest t A B)⟩⟩, ⟨⟨row37540 h.agree (rest t A B), row37541 h.agree (rest t A B)⟩, ⟨row37542 h.agree (rest t A B), row37544 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37545 h.agree (rest t A B), row37546 h.agree (rest t A B)⟩, ⟨row37547 h.agree (rest t A B), row37548 h.agree (rest t A B)⟩⟩, ⟨⟨row37549 h.agree (rest t A B), row37550 h.agree (rest t A B)⟩, ⟨row37561 h.agree (rest t A B), row37562 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row37596 h.agree (rest t A B), row37677 h.agree (rest t A B)⟩, ⟨row37678 h.agree (rest t A B), row37679 h.agree (rest t A B)⟩⟩, ⟨⟨row37680 h.agree (rest t A B), row37681 h.agree (rest t A B)⟩, ⟨row37682 h.agree (rest t A B), row37683 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37684 h.agree (rest t A B), row37688 h.agree (rest t A B)⟩, ⟨row37690 h.agree (rest t A B), row37693 h.agree (rest t A B)⟩⟩, ⟨⟨row37694 h.agree (rest t A B), row37696 h.agree (rest t A B)⟩, ⟨row37700 h.agree (rest t A B), row37701 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row37702 h.agree (rest t A B), row37707 h.agree (rest t A B)⟩, ⟨row37708 h.agree (rest t A B), row37711 h.agree (rest t A B)⟩⟩, ⟨⟨row37712 h.agree (rest t A B), row37714 h.agree (rest t A B)⟩, ⟨row37873 h.agree (rest t A B), row37874 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37875 h.agree (rest t A B), row37876 h.agree (rest t A B)⟩, ⟨row37877 h.agree (rest t A B), row37878 h.agree (rest t A B)⟩⟩, ⟨⟨row37879 h.agree (rest t A B), row37880 h.agree (rest t A B)⟩, ⟨row37881 h.agree (rest t A B), row37882 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row37883 h.agree (rest t A B), row37884 h.agree (rest t A B)⟩, ⟨row37885 h.agree (rest t A B), row37887 h.agree (rest t A B)⟩⟩, ⟨⟨row37888 h.agree (rest t A B), row37889 h.agree (rest t A B)⟩, ⟨row37890 h.agree (rest t A B), row37891 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row37892 h.agree (rest t A B), row37895 h.agree (rest t A B)⟩, ⟨row37896 h.agree (rest t A B), row37897 h.agree (rest t A B)⟩⟩, ⟨⟨row37898 h.agree (rest t A B), row37899 h.agree (rest t A B)⟩, ⟨row37900 h.agree (rest t A B), row37924 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row38021 h.agree (rest t A B), row38022 h.agree (rest t A B)⟩, ⟨row38023 h.agree (rest t A B), row38024 h.agree (rest t A B)⟩⟩, ⟨⟨row38025 h.agree (rest t A B), row38027 h.agree (rest t A B)⟩, ⟨row38028 h.agree (rest t A B), row38029 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row38030 h.agree (rest t A B), row38033 h.agree (rest t A B)⟩, ⟨row38034 h.agree (rest t A B), row38036 h.agree (rest t A B)⟩⟩, ⟨⟨row38037 h.agree (rest t A B), row38038 h.agree (rest t A B)⟩, ⟨row38039 h.agree (rest t A B), row38044 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row38046 h.agree (rest t A B), row38047 h.agree (rest t A B)⟩, ⟨row38048 h.agree (rest t A B), row38049 h.agree (rest t A B)⟩⟩, ⟨⟨row38050 h.agree (rest t A B), row38051 h.agree (rest t A B)⟩, ⟨row38052 h.agree (rest t A B), row38055 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row38056 h.agree (rest t A B), row38217 h.agree (rest t A B)⟩, ⟨row38218 h.agree (rest t A B), row38219 h.agree (rest t A B)⟩⟩, ⟨⟨row38220 h.agree (rest t A B), row38222 h.agree (rest t A B)⟩, ⟨row38223 h.agree (rest t A B), row38224 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row38225 h.agree (rest t A B), row38226 h.agree (rest t A B)⟩, ⟨row38227 h.agree (rest t A B), row38228 h.agree (rest t A B)⟩⟩, ⟨⟨row38229 h.agree (rest t A B), row38230 h.agree (rest t A B)⟩, ⟨row38231 h.agree (rest t A B), row38232 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row38242 h.agree (rest t A B), row38395 h.agree (rest t A B)⟩, ⟨row38396 h.agree (rest t A B), row38397 h.agree (rest t A B)⟩⟩, ⟨⟨row38398 h.agree (rest t A B), row38399 h.agree (rest t A B)⟩, ⟨row38400 h.agree (rest t A B), row38401 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row38402 h.agree (rest t A B), row38403 h.agree (rest t A B)⟩, ⟨row38404 h.agree (rest t A B), row38405 h.agree (rest t A B)⟩⟩, ⟨⟨row38406 h.agree (rest t A B), row38407 h.agree (rest t A B)⟩, ⟨row38408 h.agree (rest t A B), row38409 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row38410 h.agree (rest t A B), row38413 h.agree (rest t A B)⟩, ⟨row38414 h.agree (rest t A B), row38415 h.agree (rest t A B)⟩⟩, ⟨⟨row38416 h.agree (rest t A B), row38420 h.agree (rest t A B)⟩, ⟨row38421 h.agree (rest t A B), row38422 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row38595 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row38596 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩, ⟨row38604 h.agree (rest t A B), row38606 h.agree (rest t A B)⟩⟩, ⟨⟨row38730 h.agree (rest t A B), row38750 h.agree (rest t A B)⟩, ⟨row38846 h.agree (rest t A B), row38848 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row39014 h.agree (rest t A B), row39018 h.agree (rest t A B)⟩, ⟨row39190 h.agree (rest t A B), row39192 h.agree (rest t A B)⟩⟩, ⟨⟨row39198 h.agree (rest t A B), row39230 h.agree (rest t A B)⟩, ⟨row39384 h.agree (rest t A B), row39386 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row39390 h.agree (rest t A B), row39392 h.agree (rest t A B)⟩, ⟨row39582 h.agree (rest t A B), row39596 h.agree (rest t A B)⟩⟩, ⟨⟨row39600 h.agree (rest t A B), row39794 h.agree (rest t A B)⟩, ⟨row39802 h.agree (rest t A B), row39972 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row39976 h.agree (rest t A B), row39981 h.agree (rest t A B)⟩, ⟨row39990 h.agree (rest t A B), row40105 h.agree (rest t A B)⟩⟩, ⟨⟨row40108 h.agree (rest t A B), row40112 h.agree (rest t A B)⟩, ⟨row40221 h.agree (rest t A B), row40227 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row40230 h.agree (rest t A B), row40416 h.agree (rest t A B)⟩, ⟨row40423 h.agree (rest t A B), row40424 h.agree (rest t A B)⟩⟩, ⟨⟨row40610 h.agree (rest t A B), row40778 h.agree (rest t A B)⟩, ⟨row40968 h.agree (rest t A B), row40974 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41168 h.agree (rest t A B), row41178 h.agree (rest t A B)⟩, ⟨row41348 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row41352 h.agree (rest t A B)⟩⟩, ⟨⟨row41355 h.agree (rest t A B), row41356 h.agree (rest t A B)⟩, ⟨row41357 h.agree (rest t A B), row41359 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row41360 h.agree (rest t A B), row41361 h.agree (rest t A B)⟩, ⟨row41362 h.agree (rest t A B), row41365 h.agree (rest t A B)⟩⟩, ⟨⟨row41366 h.agree (rest t A B), row41385 h.agree (rest t A B)⟩, ⟨row41473 h.agree (rest t A B), row41474 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41479 h.agree (rest t A B), row41481 h.agree (rest t A B)⟩, ⟨row41482 h.agree (rest t A B), row41483 h.agree (rest t A B)⟩⟩, ⟨⟨row41484 h.agree (rest t A B), row41485 h.agree (rest t A B)⟩, ⟨row41486 h.agree (rest t A B), row41487 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row41488 h.agree (rest t A B), row41489 h.agree (rest t A B)⟩, ⟨row41490 h.agree (rest t A B), row41491 h.agree (rest t A B)⟩⟩, ⟨⟨row41493 h.agree (rest t A B), row41494 h.agree (rest t A B)⟩, ⟨row41495 h.agree (rest t A B), row41496 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41560 h.agree (rest t A B), row41673 h.agree (rest t A B)⟩, ⟨row41674 h.agree (rest t A B), row41675 h.agree (rest t A B)⟩⟩, ⟨⟨row41676 h.agree (rest t A B), row41677 h.agree (rest t A B)⟩, ⟨row41678 h.agree (rest t A B), row41680 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row41681 h.agree (rest t A B), row41682 h.agree (rest t A B)⟩, ⟨row41683 h.agree (rest t A B), row41685 h.agree (rest t A B)⟩⟩, ⟨⟨row41687 h.agree (rest t A B), row41688 h.agree (rest t A B)⟩, ⟨row41689 h.agree (rest t A B), row41690 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41693 h.agree (rest t A B), row41695 h.agree (rest t A B)⟩, ⟨row41697 h.agree (rest t A B), row41705 h.agree (rest t A B)⟩⟩, ⟨⟨row41706 h.agree (rest t A B), row41707 h.agree (rest t A B)⟩, ⟨row41821 h.agree (rest t A B), row41822 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row41823 h.agree (rest t A B), row41824 h.agree (rest t A B)⟩, ⟨row41825 h.agree (rest t A B), row41826 h.agree (rest t A B)⟩⟩, ⟨⟨row41827 h.agree (rest t A B), row41828 h.agree (rest t A B)⟩, ⟨row41829 h.agree (rest t A B), row41830 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41832 h.agree (rest t A B), row41833 h.agree (rest t A B)⟩, ⟨row41834 h.agree (rest t A B), row41835 h.agree (rest t A B)⟩⟩, ⟨⟨row41837 h.agree (rest t A B), row41838 h.agree (rest t A B)⟩, ⟨row41839 h.agree (rest t A B), row41841 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row41843 h.agree (rest t A B), row41844 h.agree (rest t A B)⟩, ⟨row41845 h.agree (rest t A B), row41848 h.agree (rest t A B)⟩⟩, ⟨⟨row41849 h.agree (rest t A B), row41850 h.agree (rest t A B)⟩, ⟨row41851 h.agree (rest t A B), row41853 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row41862 h.agree (rest t A B), row42017 h.agree (rest t A B)⟩, ⟨row42018 h.agree (rest t A B), row42019 h.agree (rest t A B)⟩⟩, ⟨⟨row42020 h.agree (rest t A B), row42021 h.agree (rest t A B)⟩, ⟨row42024 h.agree (rest t A B), row42025 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨row42027 h.agree (rest t A B), row42028 h.agree (rest t A B)⟩, ⟨row42030 h.agree (rest t A B), row42031 h.agree (rest t A B)⟩⟩, ⟨⟨row42034 h.agree (rest t A B), row42036 h.agree (rest t A B)⟩, ⟨row42037 h.agree (rest t A B), row42039 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42043 h.agree (rest t A B), row42044 h.agree (rest t A B)⟩, ⟨row42050 h.agree (rest t A B), row42165 h.agree (rest t A B)⟩⟩, ⟨⟨row42166 h.agree (rest t A B), row42167 h.agree (rest t A B)⟩, ⟨row42168 h.agree (rest t A B), row42169 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row42170 h.agree (rest t A B), row42171 h.agree (rest t A B)⟩, ⟨row42172 h.agree (rest t A B), row42173 h.agree (rest t A B)⟩⟩, ⟨⟨row42177 h.agree (rest t A B), row42182 h.agree (rest t A B)⟩, ⟨row42184 h.agree (rest t A B), row42188 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42189 h.agree (rest t A B), row42190 h.agree (rest t A B)⟩, ⟨row42191 h.agree (rest t A B), row42193 h.agree (rest t A B)⟩⟩, ⟨⟨row42195 h.agree (rest t A B), row42197 h.agree (rest t A B)⟩, ⟨row42199 h.agree (rest t A B), row42200 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row42201 h.agree (rest t A B), row42202 h.agree (rest t A B)⟩, ⟨row42238 h.agree (rest t A B), row42361 h.agree (rest t A B)⟩⟩, ⟨⟨row42362 h.agree (rest t A B), row42363 h.agree (rest t A B)⟩, ⟨row42364 h.agree (rest t A B), row42365 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42366 h.agree (rest t A B), row42367 h.agree (rest t A B)⟩, ⟨row42368 h.agree (rest t A B), row42369 h.agree (rest t A B)⟩⟩, ⟨⟨row42371 h.agree (rest t A B), row42372 h.agree (rest t A B)⟩, ⟨row42373 h.agree (rest t A B), row42374 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row42375 h.agree (rest t A B), row42376 h.agree (rest t A B)⟩, ⟨row42386 h.agree (rest t A B), row42408 h.agree (rest t A B)⟩⟩, ⟨⟨row42539 h.agree (rest t A B), row42540 h.agree (rest t A B)⟩, ⟨row42541 h.agree (rest t A B), row42542 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42543 h.agree (rest t A B), row42544 h.agree (rest t A B)⟩, ⟨row42546 h.agree (rest t A B), row42549 h.agree (rest t A B)⟩⟩, ⟨⟨row42550 h.agree (rest t A B), row42551 h.agree (rest t A B)⟩, ⟨row42553 h.agree (rest t A B), row42557 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨row42558 h.agree (rest t A B), row42560 h.agree (rest t A B)⟩, ⟨row42563 h.agree (rest t A B), row42564 h.agree (rest t A B)⟩⟩, ⟨⟨row42566 h.agree (rest t A B), row42567 h.agree (rest t A B)⟩, ⟨row42739 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row42740 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩, ⟨⟨⟨row42741 h.agree (rest t A B), row42742 h.agree (rest t A B)⟩, ⟨row42743 h.agree (rest t A B), row42744 h.agree (rest t A B)⟩⟩, ⟨⟨row42745 h.agree (rest t A B), row42749 h.agree (rest t A B)⟩, ⟨row42750 h.agree (rest t A B), row42751 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row42752 h.agree (rest t A B), row42755 h.agree (rest t A B)⟩, ⟨row42757 h.agree (rest t A B), row42758 h.agree (rest t A B)⟩⟩, ⟨⟨row42865 h.agree (rest t A B), row42866 h.agree (rest t A B)⟩, ⟨row42867 h.agree (rest t A B), row42871 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row42872 h.agree (rest t A B), row42874 h.agree (rest t A B)⟩, ⟨row42875 h.agree (rest t A B), row42876 h.agree (rest t A B)⟩⟩, ⟨⟨row42877 h.agree (rest t A B), row42878 h.agree (rest t A B)⟩, ⟨row42879 h.agree (rest t A B), row42880 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row42881 h.agree (rest t A B), row42883 h.agree (rest t A B)⟩, ⟨row42887 h.agree (rest t A B), row43065 h.agree (rest t A B)⟩⟩, ⟨⟨row43066 h.agree (rest t A B), row43067 h.agree (rest t A B)⟩, ⟨row43068 h.agree (rest t A B), row43069 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43073 h.agree (rest t A B), row43074 h.agree (rest t A B)⟩, ⟨row43077 h.agree (rest t A B), row43078 h.agree (rest t A B)⟩⟩, ⟨⟨row43079 h.agree (rest t A B), row43081 h.agree (rest t A B)⟩, ⟨row43083 h.agree (rest t A B), row43088 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row43089 h.agree (rest t A B), row43097 h.agree (rest t A B)⟩, ⟨row43098 h.agree (rest t A B), row43213 h.agree (rest t A B)⟩⟩, ⟨⟨row43214 h.agree (rest t A B), row43215 h.agree (rest t A B)⟩, ⟨row43217 h.agree (rest t A B), row43218 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43224 h.agree (rest t A B), row43225 h.agree (rest t A B)⟩, ⟨row43227 h.agree (rest t A B), row43232 h.agree (rest t A B)⟩⟩, ⟨⟨row43233 h.agree (rest t A B), row43235 h.agree (rest t A B)⟩, ⟨row43237 h.agree (rest t A B), row43244 h.agree (rest t A B)⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨row43245 h.agree (rest t A B), row43409 h.agree (rest t A B)⟩, ⟨row43410 h.agree (rest t A B), row43411 h.agree (rest t A B)⟩⟩, ⟨⟨row43412 h.agree (rest t A B), row43413 h.agree (rest t A B)⟩, ⟨row43414 h.agree (rest t A B), row43416 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43419 h.agree (rest t A B), row43420 h.agree (rest t A B)⟩, ⟨row43421 h.agree (rest t A B), row43423 h.agree (rest t A B)⟩⟩, ⟨⟨row43426 h.agree (rest t A B), row43427 h.agree (rest t A B)⟩, ⟨row43429 h.agree (rest t A B), row43431 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row43433 h.agree (rest t A B), row43435 h.agree (rest t A B)⟩, ⟨row43436 h.agree (rest t A B), row43557 h.agree (rest t A B)⟩⟩, ⟨⟨row43558 h.agree (rest t A B), row43559 h.agree (rest t A B)⟩, ⟨row43560 h.agree (rest t A B), row43561 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43562 h.agree (rest t A B), row43563 h.agree (rest t A B)⟩, ⟨row43565 h.agree (rest t A B), row43569 h.agree (rest t A B)⟩⟩, ⟨⟨row43570 h.agree (rest t A B), row43571 h.agree (rest t A B)⟩, ⟨row43573 h.agree (rest t A B), row43579 h.agree (rest t A B)⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨row43580 h.agree (rest t A B), row43581 h.agree (rest t A B)⟩, ⟨row43584 h.agree (rest t A B), row43585 h.agree (rest t A B)⟩⟩, ⟨⟨row43591 h.agree (rest t A B), row43593 h.agree (rest t A B)⟩, ⟨row43754 h.agree (rest t A B), row43759 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43761 h.agree (rest t A B), row43762 h.agree (rest t A B)⟩, ⟨row43763 h.agree (rest t A B), row43764 h.agree (rest t A B)⟩⟩, ⟨⟨row43765 h.agree (rest t A B), row43767 h.agree (rest t A B)⟩, ⟨row43768 h.agree (rest t A B), row43779 h.agree (rest t A B)⟩⟩⟩⟩, ⟨⟨⟨⟨row43783 h.agree (rest t A B), row43931 h.agree (rest t A B)⟩, ⟨row43934 h.agree (rest t A B), row43941 h.agree (rest t A B)⟩⟩, ⟨⟨row43942 h.agree (rest t A B), row43943 h.agree (rest t A B)⟩, ⟨row43944 h.agree (rest t A B), row43945 h.agree (rest t A B)⟩⟩⟩, ⟨⟨⟨row43946 h.agree (rest t A B), row43949 h.agree (rest t A B)⟩, ⟨row43951 h.agree (rest t A B), row43955 h.agree (rest t A B)⟩⟩, ⟨⟨row43993 h.agree (rest t A B), row44011 h.agree (rest t A B)⟩, ⟨row44131 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb, row44132 h.agree (rest t A B) lit h.crit h.sep h.cut ha hb⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c44133 h, c44134 h⟩, ⟨c44135, c44136⟩⟩, ⟨⟨c44137, c44138⟩, ⟨c44140, c44142⟩⟩⟩, ⟨⟨⟨c44144, c44146⟩, ⟨c44148, c44149 h⟩⟩, ⟨⟨c44150, c44151⟩, ⟨c44153, c44154⟩⟩⟩⟩, ⟨⟨⟨⟨c44155, c44157⟩, ⟨c44159, c44161⟩⟩, ⟨⟨c44163, c44164 h⟩, ⟨c44165 h, c44166⟩⟩⟩, ⟨⟨⟨c44167, c44168⟩, ⟨c44169, c44170⟩⟩, ⟨⟨c44171, c44172⟩, ⟨c44173, c44175⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44177, c44179⟩, ⟨c44180 h, c44181⟩⟩, ⟨⟨c44182, c44183⟩, ⟨c44184, c44185⟩⟩⟩, ⟨⟨⟨c44186, c44188⟩, ⟨c44190, c44191 h⟩⟩, ⟨⟨c44192, c44194⟩, ⟨c44195 h, c44196 h⟩⟩⟩⟩, ⟨⟨⟨⟨c44197, c44198⟩, ⟨c44199, c44200⟩⟩, ⟨⟨c44201, c44202⟩, ⟨c44203, c44204⟩⟩⟩, ⟨⟨⟨c44206, c44207 h⟩, ⟨c44208, c44209 h⟩⟩, ⟨⟨c44210, c44211 h⟩, ⟨c44212, c44213⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c44214, c44215⟩, ⟨c44216, c44217⟩⟩, ⟨⟨c44219, c44221⟩, ⟨c44223, c44225⟩⟩⟩, ⟨⟨⟨c44226 h, c44227 h⟩, ⟨c44228, c44229⟩⟩, ⟨⟨c44230, c44231⟩, ⟨c44233, c44235⟩⟩⟩⟩, ⟨⟨⟨⟨c44237, c44239⟩, ⟨c44241, c44242 h⟩⟩, ⟨⟨c44243, c44244⟩, ⟨c44245, c44246⟩⟩⟩, ⟨⟨⟨c44247, c44248⟩, ⟨c44252, c44254⟩⟩, ⟨⟨c44256, c44257 h⟩, ⟨c44258 h, c44261 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44262 h, c44264 h⟩, ⟨c44265 h, c44266 h⟩⟩, ⟨⟨c44267, c44268⟩, ⟨c44269, c44270⟩⟩⟩, ⟨⟨⟨c44271, c44272⟩, ⟨c44274, c44276⟩⟩, ⟨⟨c44278, c44280⟩, ⟨c44281 h, c44282⟩⟩⟩⟩, ⟨⟨⟨⟨c44283, c44285⟩, ⟨c44287, c44289⟩⟩, ⟨⟨c44291, c44293⟩, ⟨c44295, c44296 h⟩⟩⟩, ⟨⟨⟨c44297 h, c44298⟩, ⟨c44299, c44300⟩⟩, ⟨⟨c44301, c44302⟩, ⟨c44303, c44304⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c44305, c44307⟩, ⟨c44309, c44310 h⟩⟩, ⟨⟨c44311, c44312 h⟩, ⟨c44313, c44314⟩⟩⟩, ⟨⟨⟨c44315, c44316⟩, ⟨c44317, c44318⟩⟩, ⟨⟨c44320, c44322⟩, ⟨c44324, c44326⟩⟩⟩⟩, ⟨⟨⟨⟨c44327 h, c44328 h⟩, ⟨c44329, c44330⟩⟩, ⟨⟨c44331, c44332⟩, ⟨c44333, c44334⟩⟩⟩, ⟨⟨⟨c44335, c44336⟩, ⟨c44338, c44340⟩⟩, ⟨⟨c44342, c44343 h⟩, ⟨c44344, c44345⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44346, c44347⟩, ⟨c44349, c44350⟩⟩, ⟨⟨c44351, c44358 h⟩, ⟨c44359 h, c44360⟩⟩⟩, ⟨⟨⟨c44361, c44362⟩, ⟨c44363, c44364⟩⟩, ⟨⟨c44365, c44366⟩, ⟨c44367, c44369⟩⟩⟩⟩, ⟨⟨⟨⟨c44371, c44373⟩, ⟨c44374 h, c44375⟩⟩, ⟨⟨c44376, c44377⟩, ⟨c44378, c44380⟩⟩⟩, ⟨⟨⟨c44382, c44384⟩, ⟨c44386, c44388⟩⟩, ⟨⟨c44389 h, c44390 h⟩, ⟨c44392 h, c44393 h⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c44394 h, c44396 h⟩, ⟨c44397 h, c44398 h⟩⟩, ⟨⟨c44399, c44400⟩, ⟨c44401, c44402⟩⟩⟩, ⟨⟨⟨c44403, c44404⟩, ⟨c44408, c44410⟩⟩, ⟨⟨c44412, c44413 h⟩, ⟨c44414, c44416⟩⟩⟩⟩, ⟨⟨⟨⟨c44417, c44418⟩, ⟨c44419, c44423⟩⟩, ⟨⟨c44425, c44427⟩, ⟨c44428 h, c44429 h⟩⟩⟩, ⟨⟨⟨c44430, c44431⟩, ⟨c44432, c44433⟩⟩, ⟨⟨c44434, c44435⟩, ⟨c44436, c44437⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44439, c44441⟩, ⟨c44443, c44444 h⟩⟩, ⟨⟨c44445, c44446⟩, ⟨c44447, c44448⟩⟩⟩, ⟨⟨⟨c44449, c44450⟩, ⟨c44452, c44454⟩⟩, ⟨⟨c44456, c44458⟩, ⟨c44459 h, c44460 h⟩⟩⟩⟩, ⟨⟨⟨⟨c44461, c44462⟩, ⟨c44463, c44464⟩⟩, ⟨⟨c44466, c44468⟩, ⟨c44470, c44472⟩⟩⟩, ⟨⟨⟨c44474, c44475 h⟩, ⟨c44476, c44477⟩⟩, ⟨⟨c44478, c44479⟩, ⟨c44481, c44483⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c44485, c44487⟩, ⟨c44489, c44490 h⟩⟩, ⟨⟨c44491 h, c44492⟩, ⟨c44493, c44494⟩⟩⟩, ⟨⟨⟨c44495, c44496⟩, ⟨c44497, c44498⟩⟩, ⟨⟨c44501, c44503⟩, ⟨c44505, c44506 h⟩⟩⟩⟩, ⟨⟨⟨⟨c44507, c44508⟩, ⟨c44509, c44510⟩⟩, ⟨⟨c44511, c44512⟩, ⟨c44514, c44516⟩⟩⟩, ⟨⟨⟨c44518, c44520⟩, ⟨c44521 h, c44522 h⟩⟩, ⟨⟨c44524 h, c44525 h⟩, ⟨c44526 h, c44529 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44530 h, c44531⟩, ⟨c44532, c44533⟩⟩, ⟨⟨c44534, c44535⟩, ⟨c44536, c44538⟩⟩⟩, ⟨⟨⟨c44540, c44542⟩, ⟨c44544, c44545 h⟩⟩, ⟨⟨c44546, c44547⟩, ⟨c44549, c44550⟩⟩⟩⟩, ⟨⟨⟨⟨c44551, c44553⟩, ⟨c44555, c44557⟩⟩, ⟨⟨c44559, c44560 h⟩, ⟨c44561 h, c44562⟩⟩⟩, ⟨⟨⟨c44563, c44564⟩, ⟨c44565, c44566⟩⟩, ⟨⟨c44567, c44568⟩, ⟨c44569, c44571⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c44573, c44575⟩, ⟨c44576 h, c44577⟩⟩, ⟨⟨c44578, c44579⟩, ⟨c44580, c44582⟩⟩⟩, ⟨⟨⟨c44584, c44586⟩, ⟨c44588, c44590⟩⟩, ⟨⟨c44591 h, c44592 h⟩, ⟨c44593, c44594⟩⟩⟩⟩, ⟨⟨⟨⟨c44595, c44596⟩, ⟨c44597, c44598⟩⟩, ⟨⟨c44602, c44604⟩, ⟨c44606, c44607 h⟩⟩⟩, ⟨⟨⟨c44609, c44610⟩, ⟨c44611, c44613⟩⟩, ⟨⟨c44615, c44617⟩, ⟨c44619, c44621⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44622 h, c44623 h⟩, ⟨c44624, c44625⟩⟩, ⟨⟨c44626, c44627⟩, ⟨c44628, c44629⟩⟩⟩, ⟨⟨⟨c44631, c44633⟩, ⟨c44635, c44637⟩⟩, ⟨⟨c44638 h, c44639⟩, ⟨c44640, c44641⟩⟩⟩⟩, ⟨⟨⟨⟨c44642, c44643⟩, ⟨c44644, c44645⟩⟩, ⟨⟨c44646, c44648⟩, ⟨c44650, c44652⟩⟩⟩, ⟨⟨⟨c44653 h, c44654 h⟩, ⟨c44656 h, c44657 h⟩⟩, ⟨⟨c44658 h, c44660 h⟩, ⟨c44661 h, c44662 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c44663, c44664⟩, ⟨c44665, c44666⟩⟩, ⟨⟨c44667, c44668⟩, ⟨c44670, c44672⟩⟩⟩, ⟨⟨⟨c44674, c44676⟩, ⟨c44677 h, c44678⟩⟩, ⟨⟨c44679, c44680⟩, ⟨c44681, c44682⟩⟩⟩⟩, ⟨⟨⟨⟨c44683, c44685⟩, ⟨c44687, c44689⟩⟩, ⟨⟨c44691, c44692 h⟩, ⟨c44693 h, c44694⟩⟩⟩, ⟨⟨⟨c44695, c44696⟩, ⟨c44697, c44699⟩⟩, ⟨⟨c44700, c44701⟩, ⟨c44703, c44705⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44707, c44708 h⟩, ⟨c44709, c44710⟩⟩, ⟨⟨c44711, c44712⟩, ⟨c44713, c44714⟩⟩⟩, ⟨⟨⟨c44715, c44716⟩, ⟨c44718, c44720⟩⟩, ⟨⟨c44722, c44723 h⟩, ⟨c44724 h, c44725⟩⟩⟩⟩, ⟨⟨⟨⟨c44726, c44727⟩, ⟨c44728, c44729⟩⟩, ⟨⟨c44730, c44734⟩, ⟨c44736, c44738⟩⟩⟩, ⟨⟨⟨c44739 h, c44740⟩, ⟨c44741, c44742⟩⟩, ⟨⟨c44744, c44745⟩, ⟨c44749, c44751⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c44753, c44754 h⟩, ⟨c44755 h, c44756⟩⟩, ⟨⟨c44757, c44758⟩, ⟨c44759, c44760⟩⟩⟩, ⟨⟨⟨c44761, c44762⟩, ⟨c44763, c44765⟩⟩, ⟨⟨c44767, c44769⟩, ⟨c44770 h, c44771⟩⟩⟩⟩, ⟨⟨⟨⟨c44772, c44773⟩, ⟨c44774, c44775⟩⟩, ⟨⟨c44776, c44777⟩, ⟨c44778, c44780⟩⟩⟩, ⟨⟨⟨c44782, c44784⟩, ⟨c44785 h, c44786 h⟩⟩, ⟨⟨c44789 h, c44790 h⟩, ⟨c44793 h, c44794 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44795, c44796⟩, ⟨c44797, c44798⟩⟩, ⟨⟨c44800, c44804⟩, ⟨c44806, c44808⟩⟩⟩, ⟨⟨⟨c44809 h, c44810⟩, ⟨c44811, c44812⟩⟩, ⟨⟨c44813, c44814⟩, ⟨c44815, c44817⟩⟩⟩⟩, ⟨⟨⟨⟨c44819, c44821⟩, ⟨c44823, c44824 h⟩⟩, ⟨⟨c44825 h, c44826⟩, ⟨c44827, c44828⟩⟩⟩, ⟨⟨⟨c44829, c44831⟩, ⟨c44832, c44833⟩⟩, ⟨⟨c44835, c44837⟩, ⟨c44839, c44840 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c44841, c44842⟩, ⟨c44844, c44846⟩⟩, ⟨⟨c44848, c44850⟩, ⟨c44852, c44854⟩⟩⟩, ⟨⟨⟨c44855 h, c44856 h⟩, ⟨c44857, c44858⟩⟩, ⟨⟨c44859, c44860⟩, ⟨c44862, c44864⟩⟩⟩⟩, ⟨⟨⟨⟨c44866, c44868⟩, ⟨c44870, c44871 h⟩⟩, ⟨⟨c44872, c44873⟩, ⟨c44874, c44875⟩⟩⟩, ⟨⟨⟨c44877, c44879⟩, ⟨c44881, c44882 h⟩⟩, ⟨⟨c44883, c44884 h⟩, ⟨c44885, c44886 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44887 h, c44888⟩, ⟨c44889, c44890⟩⟩, ⟨⟨c44891, c44893⟩, ⟨c44895, c44897⟩⟩⟩, ⟨⟨⟨c44899, c44901⟩, ⟨c44902 h, c44903⟩⟩, ⟨⟨c44904, c44905⟩, ⟨c44906, c44907⟩⟩⟩⟩, ⟨⟨⟨⟨c44908, c44910⟩, ⟨c44912, c44914⟩⟩, ⟨⟨c44916, c44925 h⟩, ⟨c44926 h, c44927 h⟩⟩⟩, ⟨⟨⟨c44928 h, c44929 h⟩, ⟨c44930 h, c44931 h⟩⟩, ⟨⟨c44932 h, c44933 h⟩, ⟨c44934 h, c44935 h⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c44936 h, c44937 h⟩, ⟨c44938 h, c44939 h⟩⟩, ⟨⟨c44940 h, c44941 h⟩, ⟨c44942 h, c44943 h⟩⟩⟩, ⟨⟨⟨c44944 h, c44945 h⟩, ⟨c44946 h, c44947 h⟩⟩, ⟨⟨c44948 h, c44949⟩, ⟨c44950, c44952⟩⟩⟩⟩, ⟨⟨⟨⟨c44953, c44954⟩, ⟨c44957, c44958⟩⟩, ⟨⟨c44960, c44962⟩, ⟨c44964 h, c44965⟩⟩⟩, ⟨⟨⟨c44967 h, c44969⟩, ⟨c44972, c44976⟩⟩, ⟨⟨c44979, c44982⟩, ⟨c44984, c44985⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c44986, c44988⟩, ⟨c44990, c44993 h⟩⟩, ⟨⟨c44994 h, c44995 h⟩, ⟨c44996, c44997⟩⟩⟩, ⟨⟨⟨c44999, c45001⟩, ⟨c45002, c45004⟩⟩, ⟨⟨c45005, c45006⟩, ⟨c45007, c45008 h⟩⟩⟩⟩, ⟨⟨⟨⟨c45011 h, c45012⟩, ⟨c45013, c45014 h⟩⟩, ⟨⟨c45016, c45020⟩, ⟨c45023, c45027⟩⟩⟩, ⟨⟨⟨c45031, c45032⟩, ⟨c45033, c45035⟩⟩, ⟨⟨c45037, c45040 h⟩, ⟨c45041 h, c45042 h⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c45043, c45044⟩, ⟨c45046, c45047⟩⟩, ⟨⟨c45048, c45050⟩, ⟨c45051, c45052⟩⟩⟩, ⟨⟨⟨c45053, c45054⟩, ⟨c45056, c45058 h⟩⟩, ⟨⟨c45059, c45060⟩, ⟨c45061 h, c45062⟩⟩⟩⟩, ⟨⟨⟨⟨c45063, c45067⟩, ⟨c45069, c45070⟩⟩, ⟨⟨c45074, c45078⟩, ⟨c45079, c45080⟩⟩⟩, ⟨⟨⟨c45082, c45083⟩, ⟨c45084, c45087 h⟩⟩, ⟨⟨c45088 h, c45089 h⟩, ⟨c45090, c45091⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45094, c45095⟩, ⟨c45097, c45098⟩⟩, ⟨⟨c45099, c45101⟩, ⟨c45102 h, c45105 h⟩⟩⟩, ⟨⟨⟨c45106, c45107⟩, ⟨c45108 h, c45110⟩⟩, ⟨⟨c45114, c45117⟩, ⟨c45121, c45125⟩⟩⟩⟩, ⟨⟨⟨⟨c45126, c45127⟩, ⟨c45128, c45130⟩⟩, ⟨⟨c45131, c45134 h⟩, ⟨c45135 h, c45136 h⟩⟩⟩, ⟨⟨⟨c45137, c45138⟩, ⟨c45139, c45140⟩⟩, ⟨⟨c45141, c45142⟩, ⟨c45144, c45145⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c45146, c45147⟩, ⟨c45148, c45150⟩⟩, ⟨⟨c45151, c45152 h⟩, ⟨c45153, c45154⟩⟩⟩, ⟨⟨⟨c45155 h, c45156⟩, ⟨c45157, c45158⟩⟩, ⟨⟨c45161, c45163⟩, ⟨c45164, c45165⟩⟩⟩⟩, ⟨⟨⟨⟨c45168, c45172⟩, ⟨c45173, c45174⟩⟩, ⟨⟨c45175, c45176⟩, ⟨c45177, c45178⟩⟩⟩, ⟨⟨⟨c45181 h, c45182 h⟩, ⟨c45183 h, c45185⟩⟩, ⟨⟨c45187, c45189⟩, ⟨c45191, c45192⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45193, c45195⟩, ⟨c45199 h, c45200⟩⟩, ⟨⟨c45201, c45204⟩, ⟨c45207, c45208⟩⟩⟩, ⟨⟨⟨c45211, c45214⟩, ⟨c45215, c45219⟩⟩, ⟨⟨c45220, c45221⟩, ⟨c45223, c45224⟩⟩⟩⟩, ⟨⟨⟨⟨c45225, c45228 h⟩, ⟨c45229 h, c45230 h⟩⟩, ⟨⟨c45231, c45232⟩, ⟨c45233, c45235⟩⟩⟩, ⟨⟨⟨c45236, c45237⟩, ⟨c45239, c45240⟩⟩, ⟨⟨c45241, c45242⟩, ⟨c45243 h, c45244⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c45246 h, c45247⟩, ⟨c45248, c45249 h⟩⟩, ⟨⟨c45251, c45254⟩, ⟨c45255, c45258⟩⟩⟩, ⟨⟨⟨c45261, c45262⟩, ⟨c45266, c45267⟩⟩, ⟨⟨c45268, c45271⟩, ⟨c45272, c45275 h⟩⟩⟩⟩, ⟨⟨⟨⟨c45276 h, c45277 h⟩, ⟨c45278, c45279⟩⟩, ⟨⟨c45281, c45282⟩, ⟨c45283, c45286⟩⟩⟩, ⟨⟨⟨c45287, c45289⟩, ⟨c45290 h, c45293 h⟩⟩, ⟨⟨c45294, c45296 h⟩, ⟨c45298, c45301⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45305, c45308⟩, ⟨c45313, c45315⟩⟩, ⟨⟨c45317, c45318⟩, ⟨c45319, c45321⟩⟩⟩, ⟨⟨⟨c45322 h, c45323 h⟩, ⟨c45324 h, c45325⟩⟩, ⟨⟨c45326, c45327⟩, ⟨c45328, c45330⟩⟩⟩⟩, ⟨⟨⟨⟨c45333, c45334⟩, ⟨c45335, c45336⟩⟩, ⟨⟨c45337 h, c45340 h⟩, ⟨c45341, c45342⟩⟩⟩, ⟨⟨⟨c45343 h, c45344⟩, ⟨c45345, c45348⟩⟩, ⟨⟨c45349, c45351⟩, ⟨c45352, c45355⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨c45356, c45360⟩, ⟨c45362, c45363⟩⟩, ⟨⟨c45364, c45365⟩, ⟨c45366, c45368⟩⟩⟩, ⟨⟨⟨c45369 h, c45370 h⟩, ⟨c45371 h, c45372⟩⟩, ⟨⟨c45373, c45374⟩, ⟨c45375, c45377⟩⟩⟩⟩, ⟨⟨⟨⟨c45380, c45381⟩, ⟨c45383, c45385⟩⟩, ⟨⟨c45386, c45387 h⟩, ⟨c45390 h, c45392⟩⟩⟩, ⟨⟨⟨c45399, c45407⟩, ⟨c45408, c45409⟩⟩, ⟨⟨c45410, c45411⟩, ⟨c45412, c45413⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45416 h, c45417 h⟩, ⟨c45418 h, c45419⟩⟩, ⟨⟨c45420, c45421⟩, ⟨c45422, c45423⟩⟩⟩, ⟨⟨⟨c45424, c45425⟩, ⟨c45427, c45428⟩⟩, ⟨⟨c45430, c45431 h⟩, ⟨c45434 h, c45435⟩⟩⟩⟩, ⟨⟨⟨⟨c45437 h, c45439⟩, ⟨c45442, c45446⟩⟩, ⟨⟨c45449, c45454⟩, ⟨c45455, c45456⟩⟩⟩, ⟨⟨⟨c45458, c45459⟩, ⟨c45460, c45463 h⟩⟩, ⟨⟨c45464 h, c45465 h⟩, ⟨c45466, c45467⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c45469, c45471⟩, ⟨c45473, c45474⟩⟩, ⟨⟨c45475, c45476⟩, ⟨c45477, c45478 h⟩⟩⟩, ⟨⟨⟨c45481 h, c45482⟩, ⟨c45483, c45484 h⟩⟩, ⟨⟨c45485, c45486⟩, ⟨c45489, c45490⟩⟩⟩⟩, ⟨⟨⟨⟨c45492, c45493⟩, ⟨c45495, c45496⟩⟩, ⟨⟨c45497, c45499⟩, ⟨c45501, c45502⟩⟩⟩, ⟨⟨⟨c45503, c45505⟩, ⟨c45506, c45507⟩⟩, ⟨⟨c45509, c45510 h⟩, ⟨c45511 h, c45512 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45513, c45514⟩, ⟨c45516, c45517⟩⟩, ⟨⟨c45518, c45521⟩, ⟨c45522, c45523⟩⟩⟩, ⟨⟨⟨c45524, c45525 h⟩, ⟨c45527, c45528 h⟩⟩, ⟨⟨c45529, c45530⟩, ⟨c45531 h, c45532⟩⟩⟩⟩, ⟨⟨⟨⟨c45533, c45536⟩, ⟨c45537, c45539⟩⟩, ⟨⟨c45540, c45543⟩, ⟨c45544, c45548⟩⟩⟩, ⟨⟨⟨c45549, c45550⟩, ⟨c45552, c45554⟩⟩, ⟨⟨c45557 h, c45558 h⟩, ⟨c45559 h, c45560⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨c45561, c45563⟩, ⟨c45565, c45568⟩⟩, ⟨⟨c45569, c45570⟩, ⟨c45571, c45574⟩⟩⟩, ⟨⟨⟨c45575 h, c45576⟩, ⟨c45578 h, c45579⟩⟩, ⟨⟨c45580, c45582⟩, ⟨c45583, c45586⟩⟩⟩⟩, ⟨⟨⟨⟨c45587, c45589⟩, ⟨c45590, c45595⟩⟩, ⟨⟨c45596, c45597⟩, ⟨c45599, c45600⟩⟩⟩, ⟨⟨⟨c45601, c45603⟩, ⟨c45604 h, c45605 h⟩⟩, ⟨⟨c45606 h, c45607⟩, ⟨c45608, c45610⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45611, c45612⟩, ⟨c45614, c45615⟩⟩, ⟨⟨c45616, c45617⟩, ⟨c45618, c45619 h⟩⟩⟩, ⟨⟨⟨c45622 h, c45623⟩, ⟨c45624, c45625 h⟩⟩, ⟨⟨c45627, c45631⟩, ⟨c45634, c45638⟩⟩⟩⟩, ⟨⟨⟨⟨c45642, c45643⟩, ⟨c45644, c45646⟩⟩, ⟨⟨c45647, c45648⟩, ⟨c45650, c45651 h⟩⟩⟩, ⟨⟨⟨c45652 h, c45653 h⟩, ⟨c45654, c45655⟩⟩, ⟨⟨c45657, c45658⟩, ⟨c45659, c45662⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c45663, c45664⟩, ⟨c45665, c45666 h⟩⟩, ⟨⟨c45667, c45669 h⟩, ⟨c45670, c45671⟩⟩⟩, ⟨⟨⟨c45672 h, c45674⟩, ⟨c45675, c45677⟩⟩, ⟨⟨c45678, c45681⟩, ⟨c45682, c45684⟩⟩⟩⟩, ⟨⟨⟨⟨c45685, c45689⟩, ⟨c45690, c45691⟩⟩, ⟨⟨c45693, c45694⟩, ⟨c45695, c45697⟩⟩⟩, ⟨⟨⟨c45698 h, c45699 h⟩, ⟨c45700 h, c45701⟩⟩, ⟨⟨c45702, c45706⟩, ⟨c45709, c45710⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45711, c45712⟩, ⟨c45713 h, c45716 h⟩⟩, ⟨⟨c45717, c45718⟩, ⟨c45719 h, c45720⟩⟩⟩, ⟨⟨⟨c45721, c45724⟩, ⟨c45725, c45727⟩⟩, ⟨⟨c45728, c45731⟩, ⟨c45732, c45736⟩⟩⟩⟩, ⟨⟨⟨⟨c45737, c45738⟩, ⟨c45742, c45745 h⟩⟩, ⟨⟨c45746 h, c45747 h⟩, ⟨c45748, c45749⟩⟩⟩, ⟨⟨⟨c45751, c45753⟩, ⟨c45755, c45756⟩⟩, ⟨⟨c45757, c45758⟩, ⟨c45759, c45762⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨c45763 h, c45764⟩, ⟨c45766 h, c45768⟩⟩, ⟨⟨c45770, c45771⟩, ⟨c45775, c45777⟩⟩⟩, ⟨⟨⟨c45778, c45783⟩, ⟨c45784, c45785⟩⟩, ⟨⟨c45787, c45789⟩, ⟨c45791, c45792 h⟩⟩⟩⟩, ⟨⟨⟨⟨c45793 h, c45794 h⟩, ⟨c45795, c45796⟩⟩, ⟨⟨c45798, c45799⟩, ⟨c45800, c45803⟩⟩⟩, ⟨⟨⟨c45804, c45805⟩, ⟨c45806, c45807 h⟩⟩, ⟨⟨c45810 h, c45811⟩, ⟨c45812, c45813 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45814, c45815⟩, ⟨c45818, c45819⟩⟩, ⟨⟨c45821, c45822⟩, ⟨c45825, c45826⟩⟩⟩, ⟨⟨⟨c45830, c45831⟩, ⟨c45832, c45834⟩⟩, ⟨⟨c45835, c45836⟩, ⟨c45839 h, c45840 h⟩⟩⟩⟩, ⟨⟨⟨⟨c45841 h, c45842⟩, ⟨c45843, c45846⟩⟩, ⟨⟨c45847, c45850⟩, ⟨c45851, c45853⟩⟩⟩, ⟨⟨⟨c45854 h, c45856⟩, ⟨c45857 h, c45859⟩⟩, ⟨⟨c45866, c45873⟩, ⟨c45877, c45878⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c45879, c45881⟩, ⟨c45882, c45883⟩⟩, ⟨⟨c45885, c45886 h⟩, ⟨c45887 h, c45888 h⟩⟩⟩, ⟨⟨⟨c45889, c45890⟩, ⟨c45892, c45894⟩⟩, ⟨⟨c45897, c45898⟩, ⟨c45899, c45900⟩⟩⟩⟩, ⟨⟨⟨⟨c45901 h, c45902⟩, ⟨c45904 h, c45905⟩⟩, ⟨⟨c45906, c45907 h⟩, ⟨c45909, c45913⟩⟩⟩, ⟨⟨⟨c45916, c45920⟩, ⟨c45924, c45925⟩⟩, ⟨⟨c45926, c45928⟩, ⟨c45930, c45933 h⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c45934 h, c45935 h⟩, ⟨c45936, c45937⟩⟩, ⟨⟨c45939, c45941⟩, ⟨c45944, c45945⟩⟩⟩, ⟨⟨⟨c45946, c45947⟩, ⟨c45948 h, c45951 h⟩⟩, ⟨⟨c45952, c45953⟩, ⟨c45954 h, c45956⟩⟩⟩⟩, ⟨⟨⟨⟨c45959, c45960⟩, ⟨c45963, c45966⟩⟩, ⟨⟨c45967, c45971⟩, ⟨c45973, c45975⟩⟩⟩, ⟨⟨⟨c45977, c45980 h⟩, ⟨c45981 h, c45982 h⟩⟩, ⟨⟨c45983, c45984⟩, ⟨c45986, c45988⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨c45991, c45992⟩, ⟨c45993, c45994⟩⟩, ⟨⟨c45995 h, c45996⟩, ⟨c45998 h, c45999⟩⟩⟩, ⟨⟨⟨c46000, c46001 h⟩, ⟨c46002, c46003⟩⟩, ⟨⟨c46006, c46007⟩, ⟨c46009, c46010⟩⟩⟩⟩, ⟨⟨⟨⟨c46013, c46014⟩, ⟨c46018, c46019⟩⟩, ⟨⟨c46020, c46022⟩, ⟨c46023, c46024⟩⟩⟩, ⟨⟨⟨c46027 h, c46028 h⟩, ⟨c46029 h, c46030⟩⟩, ⟨⟨c46031, c46033⟩, ⟨c46034, c46035⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨c46038, c46039⟩, ⟨c46041, c46042 h⟩⟩, ⟨⟨c46045 h, c46046⟩, ⟨c46048 h, c46050⟩⟩⟩, ⟨⟨⟨c46053, c46057⟩, ⟨c46060, c46065⟩⟩, ⟨⟨c46066, c46067⟩, ⟨c46069, c46071⟩⟩⟩⟩, ⟨⟨c46074 h, c46075 h⟩, c46076 h⟩⟩⟩⟩⟩⟩⟩)
#print axioms exclude
end Section6Pilot.Assemble35617
