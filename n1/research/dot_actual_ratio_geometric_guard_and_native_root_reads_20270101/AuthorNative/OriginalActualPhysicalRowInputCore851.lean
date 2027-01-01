import OriginalActualPhysicalRowsBuild851
namespace XuGap.ActualPhysicalRowPriceBinding851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualPhysicalRowsBuild851
 ActualSixPhysicalRows851
open scoped Matrix BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C]

variable {n m:ℕ} [NeZero n] [NeZero m]

/-- Native physical record on the actual fine/coarse geometries.
Truncated transported kernel rows retain their true indices. -/
structure Input where
  U:Config n
  V:Config m
  fx:F→Site n
  fμ:F→Fin 4
  fν:F→Fin 4
  cx:C→Site m
  cμ:C→Fin 4
  cν:C→Fin 4
  bond:B→Link m
  Q:B→SU2
  cd:ℝ
  bf:ℝ
  t:ℝ
  κ:ℝ
  cdc:ℝ
  bc:ℝ
  tc:ℝ
  rsel:ℝ
  df:F→F→ℝ
  dc:C→C→ℝ
  ell:Matrix (F×Fin 3) (F×Fin 3) ℝ
  ellc:Matrix (C×Fin 3) (C×Fin 3) ℝ
  M:Matrix (InputRow F B) (CC C) ℝ
  N:Matrix K (CC C) ℝ

def Input.eval (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)):Rows F B C K :=
  physicalRows X.U X.V X.fx X.fμ X.fν X.cx X.cμ X.cν X.bond X.Q
    X.cd X.bf X.t X.κ X.cdc X.bc X.tc X.rsel X.df X.dc X.ell X.ellc X.M X.N

def Input.fineGroup (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(p:F):SU2:=
  plaquetteGroup X.U (X.fx p) (X.fμ p) (X.fν p)
def Input.noiseGroup (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(b:B):SU2:=
  X.V (X.bond b)*(X.Q b)⁻¹
def Input.coarseGroup (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))(q:C):SU2:=
  plaquetteGroup X.V (X.cx q) (X.cμ q) (X.cν q)


end
end XuGap.ActualPhysicalRowPriceBinding851
#print axioms XuGap.ActualPhysicalRowPriceBinding851.Input.eval
