import OriginalActualPhysicalRowPriceBinding851
import ActualOldNativeHeldSixEnergyReadEq432
/-! Literal original Input variation at fixed coarse/transport
data. Isolate structural projections before substituting the
large original predictor and transported ell terms. No new physical
input assumptions and no modified row formula. -/
namespace XuGap.ActualPhysicalRowPriceBinding851
open ActualFiniteSU2OverlapU01 ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{F B C K:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq C]

def actualOldNativeInputRawReplacement432
    (X:@Input F B C K n m)(U:Config n)(Q:B→SU2)
    (fx:F→Site n)(fμ fν:F→Fin 4)(bond:B→Link m)(df:F→F→ℝ)
    (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ):@Input F B C K n m where
  U:=U
  V:=X.V
  fx:=fx
  fμ:=fμ
  fν:=fν
  cx:=X.cx
  cμ:=X.cμ
  cν:=X.cν
  bond:=bond
  Q:=Q
  cd:=X.cd
  bf:=X.bf
  t:=X.t
  κ:=X.κ
  cdc:=X.cdc
  bc:=X.bc
  tc:=X.tc
  rsel:=X.rsel
  df:=df
  dc:=X.dc
  ell:=ell
  ellc:=X.ellc
  M:=X.M
  N:=X.N

theorem actualOldNativeInputRawReplacementFixedRows432
    (X:@Input F B C K n m)(U V:Config n)(Q Q':B→SU2)
    (fx:F→Site n)(fμ fν:F→Fin 4)(bond:B→Link m)(df:F→F→ℝ)
    (ell ell':Matrix (F×Fin 3) (F×Fin 3) ℝ):
    ActualOldNativeHeldFixedSixRows432
      (actualOldNativeInputRawReplacement432 X U Q fx fμ fν bond df ell).eval
      (actualOldNativeInputRawReplacement432 X V Q' fx fμ fν bond df ell').eval:=by
  constructor <;> rfl

end
end XuGap.ActualPhysicalRowPriceBinding851
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacement432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementFixedRows432
