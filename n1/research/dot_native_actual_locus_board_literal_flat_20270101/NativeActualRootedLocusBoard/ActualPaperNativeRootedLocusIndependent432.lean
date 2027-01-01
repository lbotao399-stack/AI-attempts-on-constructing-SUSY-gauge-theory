import ActualPaperWilsonNativePressureScalar432
import ActualPaperNativeRootedScalar432
import ActualPaperNativeRootedPureGauge432
import ActualPaperNativeScalarCook432
import YM.CF.Scree.Locus
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1800000
variable {n:Side}
/-! Independent native Locus/finite-law registration. These literal
scalar arrays do not require the later quantitative PressB/ForceB gates.
The real CLM and array bodies are the same as those installed by the
physical pressure and force constructors; those names rebind by rfl. -/
def actualPaperNativeLocusMold432(n:Side):ℝ→L[ℝ] Cipher n:=
  actualPaperNativeMold432 n
theorem actualPaperNativeLocusMoldValue432(n:Side)(v:ℝ):
    actualPaperNativeLocusMold432 n v=hollow (↑v):=by
  exact actualPaperNativeMoldValue432 n v
def actualPaperNativeLocusRegArray432(c:Clip)(β:ℝ):RegBudget n:=
  fun X U=>actualPaperNativeLocusMold432 n (actualPaperNativeRootedScalar432 c β X U)
theorem actualPaperNativeLocusStrictGoodEq432(t:ℝ)(D:Support (More n))(U:Pane n):
    pingS t D U↔actualPaperNativeStrictGood432 t D U:=Iff.rfl
def actualPaperNativeRootedRealForceArray432(c:Clip)(b:BudgetPoint)(β r:ℝ):ForceBudget n:=
  fun X U=>actualPaperNativeLocusMold432 n (actualPaperNativeRootedForceValue432 c b β r X U.1)
theorem actualPaperNativeHollowAlg432(n:Side)(z:ℝ):
    (hollow (z:ℂ):Cipher n)=algebraMap ℝ (Cipher n) z:=by
  exact actualPaperNativeHollowReal432 z
theorem actualPaperNativeMoldAlg432(n:Side)(r:ℝ):
    actualPaperNativeLocusMold432 n r=algebraMap ℝ (Cipher n) r:=by
  rw [actualPaperNativeLocusMoldValue432,actualPaperNativeHollowAlg432]
theorem actualPaperNativeRootedExponentL432(c:Clip)(b:BudgetPoint)(β:ℝ)(U:Pane n)
    (hEq:∀p:Cell (More n),SU.group.chord (faceValue U p)≠b.threshold):
    exponentL b (actualPaperNativeLocusRegArray432 c β) U=
      hollow ((∑X:ActualNativeStartupHub432 (More n),masked b.threshold X.val.2 (actualPaperNativeRootedScalar432 c β X) U:ℝ):ℂ):=by
  unfold exponentL numbE actualPaperNativeLocusRegArray432
  rw [actualPaperNativeHollowAlg432]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro X _
  have he:pingS b.threshold X.val.2 U↔Healthy b.threshold X.val.2 U:=
    (actualPaperNativeLocusStrictGoodEq432 _ _ _).trans
      (actualPaperNativeStrictGoodHealthy432 b.threshold X.val.2 U hEq)
  by_cases h:Healthy b.threshold X.val.2 U
  · rw [Set.indicator_of_mem (show U∈{U|pingS b.threshold X.val.2 U} from he.mpr h),
      masked_eq _ _ _ _ h,actualPaperNativeMoldAlg432]
  · rw [Set.indicator_of_notMem (show U∉{U|pingS b.threshold X.val.2 U} from fun hh=>h (he.mp hh)),
      masked_ne _ _ _ _ h,map_zero]
/-- Original Scree fueled on the exact physical full rooted arrays
is the scalar embedding of the already verified finite old gas. -/
theorem actualPaperNativeRootedOriginalFueled432(c:Clip)(b:BudgetPoint)(β r:ℝ)(V:Orbit n):
    fueled b (actualPaperNativeRootedRealForceArray432 c b β r) V=
      hollow (actualPaperNativeRootedFueled432 c b β r V.1:ℂ):=by
  unfold fueled actualPaperNativeRootedFueled432
  rw [actualPaperNativeHollowAlg432]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs with h
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    unfold clamp boundF actualPaperNativeRootedRealForceArray432 actualPaperNativeRootedClamp432
    change (if pingS b.threshold (i.val.1.val.2\i.val.2) V.1 then _ else 0)=_
    rw [show pingS b.threshold (i.val.1.val.2\i.val.2) V.1=
      actualPaperNativeStrictGood432 b.threshold (i.val.1.val.2\i.val.2) V.1 from rfl]
    split_ifs <;> simp [actualPaperNativeMoldAlg432]
  · exact (map_zero (algebraMap ℝ (Cipher n))).symm
theorem actualPaperNativeRootedBoard432(c:Clip)(b:BudgetPoint)(β r:ℝ)(R:GramM n)(V:Orbit n)
    (hp:R.p=b)(hF:R.F=actualPaperNativeLocusRegArray432 c β)
    (hK:R.K=actualPaperNativeRootedRealForceArray432 c b β r)(hs:R.slip=0)
    (hEq:∀p:Cell (More n),SU.group.chord (faceValue V.1 p)≠b.threshold)
    (A:Op (Single n))(hA:IsStarProjection A):
    tank A (R.board V)=
      ((Real.exp (∑X:ActualNativeStartupHub432 (More n),masked b.threshold X.val.2
        (actualPaperNativeRootedScalar432 c β X) V.1)*actualPaperNativeRootedFueled432 c b β r V.1:ℝ):ℂ) • 1:=by
  unfold GramM.board
  rw [hp,hF,hK,hs,actualPaperNativeRootedExponentL432 c b β V.1 hEq,
    actualPaperNativeRootedOriginalFueled432 c b β r V,tank_eq A _ hA]
  have hz:exponentL b (0:RegBudget n) V.1=0:=by unfold exponentL numbE;simp
  rw [hz,add_zero]
  exact actualPaperNativeCookScalarBoard432 _ _ _
end
end Paper
#print axioms Paper.actualPaperNativeLocusMoldValue432
#print axioms Paper.actualPaperNativeLocusStrictGoodEq432
#print axioms Paper.actualPaperNativeRootedExponentL432
#print axioms Paper.actualPaperNativeRootedOriginalFueled432
#print axioms Paper.actualPaperNativeRootedBoard432
