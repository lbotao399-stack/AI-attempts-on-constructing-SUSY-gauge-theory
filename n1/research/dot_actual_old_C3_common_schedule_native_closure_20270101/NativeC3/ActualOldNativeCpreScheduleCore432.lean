import ActualOldNativeFstarUniformDoubleLiftCap432
import ActualOldFineComplementBeforeLWidth432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
-- Same literal definitions as root range source; shared numerical core.
def actualOldNativeCpreWidth432 (J K:ℕ)(κmin σ σ':ℝ):ℝ:=
  actualOldNativeDoubleLiftWidth432 (actualOldNativeFstarUniformWidth432 J K κmin σ σ')
def actualOldNativeCpreCap432 (J K:ℕ)(κmin σ σ' D:ℝ):ℝ:=
  let w:=actualOldNativeFstarUniformWidth432 J K κmin σ σ'
  let v:=actualOldNativeCpreWidth432 J K κmin σ σ'
  Real.exp (6*v)*actualOldNativeDoubleLiftCap432 w
    (actualOldNativeFstarUniformConstant432 J K κmin σ σ' w) D
def actualOldNativeC3Z0Cost432 (J K:ℕ)(κmin D:ℝ):ℝ:=
  (Fintype.card HistThree:ℝ)*actualOldNativeCpreCap432 J K κmin 0 0 D
end Step17Source.Occupied.HardTwo
