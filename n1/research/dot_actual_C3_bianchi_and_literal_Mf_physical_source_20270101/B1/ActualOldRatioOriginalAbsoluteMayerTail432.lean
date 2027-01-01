import ActualOldRatioAbsoluteMayerTail432
import B7ActualOldWeightedComplexMayerMajorant432

/-! Direct original absolute subset/tail majorant with the
literal strict complex exponential scalar estimate; no
arbitrary scalar hExp callback. Source-only integration. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {T:Type}[DecidableEq T](S Tail:Finset T)(a:T→ℂ)

theorem actualOldRatioOriginalAbsoluteMayerSubset432:
    (∑U∈S.powerset,∏l∈U,‖Complex.exp(a l)-1‖)≤
      Real.exp (∑l∈S,‖a l‖):=
  actualOldRatioAbsoluteSubsetProduct432 S a (fun l=>actualOldComplexMayerNormExp432 (a l))

theorem actualOldRatioOriginalAbsoluteMayerTail432:
    (∏l∈S,(1+‖Complex.exp(a l)-1‖))*
      ((∏l∈Tail,(1+‖Complex.exp(a l)-1‖))-1)≤
      (∑l∈Tail,‖a l‖)*Real.exp ((∑l∈S,‖a l‖)+(∑l∈Tail,‖a l‖)):=
  actualOldRatioAbsoluteSubsetTail432 S Tail a (fun l=>actualOldComplexMayerNormExp432 (a l))

end
end Step17Source.Occupied.Marked
