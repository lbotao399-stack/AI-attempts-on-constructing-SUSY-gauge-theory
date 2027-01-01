import ActualPaperNativeRootedLocusIndependent432
import ActualPaperSmoothRoofIdentity432
import ActualPaperNativeEmptyField432
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Paige YM.CF.Spire YM.CF.Tulip YM.CF.Brace YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.CF.SU YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
local notation "N" => CSide m B
-- Literal Honor actualPaperNativeBabyM432/vanilla definitions, with their exact original types.
-- Actual old named aliases are rfl when Honor becomes available.
def actualPaperNativeBabyM432:Male:=⟨1,by simp⟩
theorem actualPaperNativeBabyFirst432 : actualPaperNativeBabyM432=firstM:=rfl
def actualPaperNativeVanilla432(n:Side):Interest n:=⟨actualPaperNativeBabyM432,⟨0,0⟩,0⟩
/-- Literal original Sail scalar pigment and vanilla denominator
proof bodies, avoiding unrelated later Vale.Spur recursion. -/
theorem actualPaperNativePigmentZero432(n:Side)(U:Pane n):
    Pec.pigment (0:Pride n) U=0:=by
  unfold Pec.pigment Pec.lexn Pec.zinger Pec.tag
  simp [Pec.pays]
theorem actualPaperNativeVanillaDen432(n:Side)(U:Pane n):
    (actualPaperNativeVanilla432 n).P.den U=0:=by
  change colorX (k:=1) 0 U+colorX (k:=2) 0 U=_
  rw [actualPaperNativeEmptyField432 n 1,actualPaperNativeEmptyField432 n 2]
  exact add_zero _
theorem actualPaperNativeCurtain432(P:Grasp Y B e)(U:Pane N):
    relV P (actualPaperNativeVanilla432 _) U=changeM P U actualPaperNativeBabyM432:=by
  unfold relV
  simp_rw [actualPaperNativeVanillaDen432,capT]
  rw [mul_zero,zero_mul,show dg (0:Op (Single N))=0 from ?_,NormedSpace.exp_zero]
  exact act_one _
  ext
  simp [dg,dyad]
def actualPaperNativeRootedLaunch432(c:Clip)(b:BudgetPoint)(β r:ℝ)(n:Side):GramM n:=
    ⟨b,Design.top SU.group c,c,β,actualPaperNativeVanilla432 n,actualPaperNativeLocusRegArray432 c β,0,
      actualPaperNativeRootedRealForceArray432 c b β r,0⟩
/-- Actual original denominator integrand on the exact installed rooted
native arrays, when the chosen fixed smooth cutoff is supported inside
the absolute Roof k. Holds even outside the hard startup mask: if the
smooth cutoff vanishes, the same scalar amplitude is exactly zero. -/
theorem actualPaperNativeRootedDenZ432(P:Grasp Y B e)(hp:P.roundZ≤(N).val)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)
    (hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)(ht:b.threshold^2≤r^2/2)
    (T:Loom N)(hT:Roof N k e l T)(V:Orbit N)
    (hEq:∀p:Cell (More N),SU.group.chord (faceValue V.1 p)≠b.threshold):
    denZ (actualPaperNativeRootedLaunch432 c b β r N) P T V=
      (bare β V.1*∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p) • changeM P V.1 firstM:=by
  rw [←actualPaperNativeBabyFirst432]
  let R:=actualPaperNativeRootedLaunch432 c b β r N
  let A:=spar j actualPaperNativeBabyM432 (T V)
  have hA:IsStarProjection A:=(P.broadness _ hp _).projection _ (hT.paid V)
  have hb:=actualPaperNativeRootedBoard432 c b β r R V rfl rfl rfl rfl hEq A hA
  have hGauge:=actualPaperNativeRootedPureGauge432 c b β r hc hB hr ht V.1 hEq
  change denZ R P T V=_
  unfold denZ GramM.betaL
  rw [show R.J.I=0 from rfl,actualPaperNativePigmentZero432 N (T V),sub_zero,
    show spar j R.J.M (T V)=A from rfl,hb,act_smul,act_one,
    show R.J=actualPaperNativeVanilla432 N from rfl,actualPaperNativeCurtain432 P (T V)]
  unfold GramM.H0 R actualPaperNativeRootedLaunch432
  simp only [zero_sub]
  rw [smul_smul,←Complex.ofReal_neg,←Complex.ofReal_exp,←Complex.ofReal_mul]
  have hscalar:Real.exp (-(Design.top SU.group c).inChannels c b β V.1) *
      (Real.exp (∑X:ActualNativeStartupHub432 (More N),masked b.threshold X.val.2
        (actualPaperNativeRootedScalar432 c β X) V.1) *
        actualPaperNativeRootedFueled432 c b β r V.1)=
      bare β V.1*∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p:=by
    simpa only [mul_assoc] using hGauge
  rw [hscalar]
  rw [←Complex.coe_smul]
  by_cases hz:(∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p)=0
  · simp [hz]
  · rw [(actualPaperSmoothRoofIdentity432 r k e l hr hrk T hT V hz).1]
end
end Paper
#print axioms Paper.actualPaperNativeBabyFirst432
#print axioms Paper.actualPaperNativeRootedDenZ432
