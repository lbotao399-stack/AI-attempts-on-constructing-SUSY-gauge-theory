import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Literal 24 axis permutations × 16 sign choices. The actual
upstream type alias is still absent; this leaf is a candidate,
not a claim that the original namespace already defines this. -/
open scoped BigOperators
namespace FirstSignedChannelCandidate432
abbrev Channel := Equiv.Perm (Fin 4) × (Fin 4→Bool)

theorem channelCardinality : Fintype.card Channel=384 := by
  classical
  norm_num [Channel,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Nat.factorial]

theorem channelWeightSum : (∑ _h:Channel,(1/384:ℝ))=1 := by
  classical
  rw [Finset.sum_const,Finset.card_univ,channelCardinality]
  norm_num
end FirstSignedChannelCandidate432

#print axioms FirstSignedChannelCandidate432.channelCardinality
#print axioms FirstSignedChannelCandidate432.channelWeightSum
