import C21.Model

namespace C21.Graph

inductive Slot (R : Type) where
  | root (r : R)
  | centre
  | exterior
  deriving DecidableEq

end C21.Graph
