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

/-! All literal raw-facing projections, proven once with abstract
typed raw terms. At actual registered physical callers, rewriting
these avoids expensive change/unification through large Q and ell. -/
variable (X:@Input F B C K n m)(U:Config n)(Q:B→SU2)
  (fx:F→Site n)(fμ fν:F→Fin 4)(bond:B→Link m)(df:F→F→ℝ)
  (ell:Matrix (F×Fin 3) (F×Fin 3) ℝ)
local notation "Yraw" =>actualOldNativeInputRawReplacement432 X U Q fx fμ fν bond df ell
open ActualPhysicalRowsBuild851 ActualNativeCurvatureChord851 ActualU1GaugeAdmissionU01

theorem actualOldNativeInputRawReplacementFine432(p:FC F):
    (Yraw).eval.fine p=
      if p.2.1=0 then Real.sqrt X.cd*faceK U (fx p.1) (fμ p.1) (fν p.1) p.2.2
      else (ell*ᵥ(fun q:F×Fin 3=>faceK U (fx q.1) (fμ q.1) (fν q.1) q.2)) (p.1,p.2.2):=rfl

theorem actualOldNativeInputRawReplacementNoise432(b:BC B):
    (Yraw).eval.noise b=Real.sqrt X.κ*curvature (X.V (bond b.1)*(Q b.1)⁻¹) b.2:=rfl

theorem actualOldNativeInputRawReplacementChord432(p:F):
    (Yraw).eval.r p=chord (plaquetteGroup U (fx p) (fμ p) (fν p)):=rfl

theorem actualOldNativeInputRawReplacementNoiseChord432(b:B):
    (Yraw).eval.n b=chord (X.V (bond b)*(Q b)⁻¹):=rfl

theorem actualOldNativeInputRawReplacementMask432(p:F):
    (Yraw).eval.mask p=retained X.t X.rsel df (fun q=>chord (plaquetteGroup U (fx q) (fμ q) (fν q))) p:=rfl

end
end XuGap.ActualPhysicalRowPriceBinding851
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacement432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementFixedRows432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementFine432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementNoise432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementChord432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementNoiseChord432
#print axioms XuGap.ActualPhysicalRowPriceBinding851.actualOldNativeInputRawReplacementMask432
