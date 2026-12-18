import C21.EightCases

namespace C21.EightCases

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem transitionsValid : TransitionsValid := by decide +kernel

end C21.EightCases
