import ActualPaperNativeRootedDenZIndependent432
import ActualPaperNativeOrbitBoundary432
import ActualPortNativeRootedUnmarkedNormalized432
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Dial YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Brace YM.CF.Spire YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Pec YM.CF.Kennel YM.CF.Laic YM.CF.Nacre YM.CF.Font YM.CF.Cascade YM.Lattice YM.RG YM.Wilson YM.WilsonStartup MeasureTheory
open scoped Classical BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}
set_option quotPrecheck false
local notation "N" => CSide m B
/-- The original native partition is conjugated relative to the actual
rooted target beam convention. Same raw prior and independent probability
depot; no additional integrability/positivity premise or continuum limit. -/
theorem actualPaperNativeRootedPartition432(P:Grasp Y B e)(hp:P.roundZ≤(N).val)
    (c:Clip)(b:BudgetPoint)(β r k:ℝ)(l:ℕ)
    (hc:Decent c b)(hB:1≤b.B)(hr:0<r)(hrk:r≤k)(ht:b.threshold^2≤r^2/2)
    (ht2:b.threshold^2<2)(T:Loom N)(hT:Roof N k e l T):
    star (partitionZ (actualPaperNativeRootedLaunch432 c b β r N) P T)=
      actualPortRootedUnmarkedIntegral432 P c b β r (fun _ : Skin m B=>1):=by
  let R:=actualPaperNativeRootedLaunch432 c b β r N
  let F:Pane N→ℂ:=fun U=>(bare β U*∏p:Cell (More N),actualPaperNativeFaceCutoff432 r U p:ℝ) *
    inner ℂ (mateK N) (changeM P U firstM)
  have hV:(fun V:Orbit N=>beamZ N (denZ R P T V))=ᵐ[city N]
      fun V=>F V.1:=by
    filter_upwards [actualPaperNativeOrbitBoundary432 N b.threshold ht2] with V hEq
    change inner ℂ (mateK N) (denZ R P T V)=F V.1
    rw [actualPaperNativeRootedDenZ432 P hp c b β r k l hc hB hr hrk ht T hT V hEq]
    unfold F
    rw [←Complex.coe_smul,inner_smul_right]
  change star (partitionZ R P T)=_
  unfold partitionZ
  rw [integral_congr_ae hV]
  have hpull:(∫ V:Orbit N,F V.1 ∂city N)=
      ∫ U:Pane N,F U ∂YM.Wilson.prior SU.group (More N):=by
    change (∫ V:Orbit N,F V.1 ∂(YM.Wilson.prior SU.group (More N)).prod (depot N))=_
    rw [show (fun V:Orbit N=>F V.1)=(fun V:Orbit N=>F V.1*(1:ℂ)) from by funext V;simp,
      integral_prod_mul F (fun _ : Ids N => (1:ℂ))]
    simp [integral_const,probReal_univ]
  rw [hpull]
  change conj (∫U:Pane N,F U ∂YM.Wilson.prior SU.group (More N))=_
  rw [←integral_conj]
  unfold actualPortRootedUnmarkedIntegral432
  apply integral_congr_ae
  have hn:1<(More N).val:=by
    change 1<(N).val*2
    exact (show (1:ℕ)<2 by decide).trans_le
      (Nat.mul_le_mul_right 2 (Nat.one_le_of_lt (CSide m B).property))
  filter_upwards [actualPortNativeRootedGaugeWeightAE432 hn c b β r hc hB hr ht ht2] with U hU
  unfold F
  rw [map_mul,Complex.conj_ofReal,←hU,mul_one] <;> rfl
end
end Paper
#print axioms Paper.actualPaperNativeRootedPartition432
