import Section6Pilot.IndexBasicInit
namespace Section6Pilot.IndexBasic.Mask245707
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
def ws : List Word := [[0, 1, 1, 1, 2, 2, 2], [0, 1, 1, 1, 2, 2, 3], [0, 1, 1, 1, 2, 3, 2], [0, 1, 1, 1, 2, 3, 3], [0, 1, 1, 1, 2, 3, 4], [0, 1, 1, 2, 3, 3, 2], [0, 1, 1, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 4], [0, 1, 1, 2, 3, 4, 2], [0, 1, 1, 2, 3, 4, 3], [0, 1, 1, 2, 3, 4, 4], [0, 1, 1, 2, 3, 4, 5], [0, 1, 2, 1, 3, 3, 3], [0, 1, 2, 1, 3, 3, 4], [0, 1, 2, 1, 3, 4, 3], [0, 1, 2, 1, 3, 4, 4], [0, 1, 2, 1, 3, 4, 5], [0, 1, 2, 2, 3, 3, 3], [0, 1, 2, 2, 3, 3, 4], [0, 1, 2, 2, 3, 4, 3], [0, 1, 2, 2, 3, 4, 4], [0, 1, 2, 2, 3, 4, 5], [0, 1, 2, 3, 4, 4, 3], [0, 1, 2, 3, 4, 4, 4], [0, 1, 2, 3, 4, 4, 5], [0, 1, 2, 3, 4, 5, 3], [0, 1, 2, 3, 4, 5, 4], [0, 1, 2, 3, 4, 5, 5]]
theorem checked : valid 245707 ws = true := by decide +kernel
def ps := decode ws
#print axioms checked
end Section6Pilot.IndexBasic.Mask245707
