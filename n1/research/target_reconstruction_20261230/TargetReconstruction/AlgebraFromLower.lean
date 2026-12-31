import TargetReconstruction.AlgebraFromLower.Calc
import TargetReconstruction.AlgebraFromLower.Star
import TargetReconstruction.AlgebraFromLower.Field
import TargetReconstruction.AlgebraFromLower.Word
import TargetReconstruction.AlgebraFromLower.Double
import TargetReconstruction.AlgebraFromLower.Cross
import TargetReconstruction.AlgebraFromLower.Side
import TargetReconstruction.AlgebraFromLower.Pass

/-!
# The algebra for all labels from the algebra for the labels in `M`

`algebraFromLower` puts the nodes of `AlgebraFromLower/Nodes.lean` together. `AlgebraOn` and `Approximated` are hypotheses; neither has a proof here. The proof uses the right angles only: no forward cone, no other rotation, no vacuum energy.
-/

namespace TargetReconstruction

theorem algebraFromLower : AlgebraFromLower :=
  LowerAlgebra.compose Words.lawNode Lower.moveNode LowerAlgebra.calcNode LowerAlgebra.starNode LowerAlgebra.fieldNode LowerAlgebra.wordNode LowerAlgebra.doubleNode LowerAlgebra.crossNode LowerAlgebra.sideNode LowerAlgebra.passNode

end TargetReconstruction
