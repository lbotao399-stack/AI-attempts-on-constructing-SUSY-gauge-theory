import ActualOldInputMismatchLocalQUnified432
import ActualOldNativeScheduledRegisteredMismatchCore432
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q Q':Config M.val)(R:ℕ)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Y" => registeredOrdinaryInput S step row v U Ubar W Q' R
theorem actualOldNativeRegisteredMismatchLocalQAgree432(q:CC (RegisteredFace M.val))
    (hQ:∀p:BC (RegisteredBond M.val),(X).M (.inr p) q≠0→Q p.1=Q' p.1):
    ((X).M.transpose *ᵥ eAll (X).eval) q-(X).eval.coarse q=
      ((Y).M.transpose *ᵥ eAll (Y).eval) q-(Y).eval.coarse q:=
  actualOldInputMismatchLocalQCore432 (X) Q' q hQ
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMismatchLocalQAgree432
