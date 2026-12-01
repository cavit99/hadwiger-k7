import C21.CoverageCheck

namespace C21.CoverageCheck

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem tablesValid : TablesValid := by native_decide

end C21.CoverageCheck
