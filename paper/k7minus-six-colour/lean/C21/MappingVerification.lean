import C21.ProfileLabels

namespace C21.ProfileEncoding

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mappingsValid : MappingsValid := mappings_of_list (by native_decide)

end C21.ProfileEncoding
