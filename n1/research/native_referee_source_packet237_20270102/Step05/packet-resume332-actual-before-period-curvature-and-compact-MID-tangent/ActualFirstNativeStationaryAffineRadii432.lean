import ActualFirstNativeStationaryCenteredCurl432
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Explicit original local affine physical radii for large-period
stationary curvature comparison. Each has linear growth in R
at fixed L,J; no comparable global periodic affine field. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualResolventExponential851 XuGap.ActualPrincipalWeightedDefect851
open scoped BigOperators Topology
open Filter
noncomputable section

def actualFirstNativeAffineY432(L P R:ℕ):ℕ:=4*R+2*(4*P+8*P+2*L)+1
def actualFirstNativeAffineMidRadius432(L P R:ℕ):ℕ:=L*actualFirstNativeAffineY432 L P R+L+9*P
def actualFirstNativeAffineRawRadius432(L P R:ℕ):ℕ:=2*actualFirstNativeAffineMidRadius432 L P R+3+(R+2)
def actualFirstNativeAffineCoarseRadius432(L P R:ℕ):ℕ:=actualFirstNativeAffineY432 L P R+1

theorem actualFirstNativeAffineRadiiGeometry432(L P R:ℕ):
    let Y:=actualFirstNativeAffineY432 L P R
    let Pmid:=actualFirstNativeAffineMidRadius432 L P R
    let Praw:=actualFirstNativeAffineRawRadius432 L P R
    let Pcoarse:=actualFirstNativeAffineCoarseRadius432 L P R
    2*Pmid+3≤Praw ∧ Y+1≤Pcoarse ∧ L*Y+L+9*P≤Pmid ∧ R+2≤Praw ∧
      4*R+2*(4*P+8*P+2*L)+1≤Y:=by
  dsimp [actualFirstNativeAffineY432,actualFirstNativeAffineMidRadius432,actualFirstNativeAffineRawRadius432,actualFirstNativeAffineCoarseRadius432]
  omega

theorem actualFirstNativeAffineRadiiLinear432(L P R:ℕ):
    actualFirstNativeAffineRawRadius432 L P R=(8*L+1)*R+actualFirstNativeAffineRawRadius432 L P 0 ∧
    actualFirstNativeAffineCoarseRadius432 L P R=4*R+actualFirstNativeAffineCoarseRadius432 L P 0:=by
  constructor <;> simp only [actualFirstNativeAffineRawRadius432,actualFirstNativeAffineMidRadius432,actualFirstNativeAffineY432,actualFirstNativeAffineCoarseRadius432] <;> ring

theorem actualFirstNativeGeneratedHtreeRatePositive432(L P:ℕ)(κ ρ:ℝ)(hρ:0<ρ):
    let m:=actualFirstNativeGeneratedHtreeLower432 L P κ
    let B:=actualFirstNativeHtreeWeightBudget432 L P κ ρ
    let U:=B+2
    let W:=1+B/U
    let q:=(U-m)/U
    0<splitRate ρ W q:=by
  intro m B U W q
  have h0:=actualFirstNativeHtreeFloorConstantNonneg432 L P κ
  have hm:0<m:=by unfold m actualFirstNativeGeneratedHtreeLower432;positivity
  have hm1:m≤1:=by unfold m actualFirstNativeGeneratedHtreeLower432;exact inv_le_one_of_one_le₀ (by linarith)
  have hB:0≤B:=by unfold B actualFirstNativeHtreeWeightBudget432;positivity
  have hU:m<U:=by dsimp [U];linarith
  have hU0:0<U:=hm.trans hU
  have hW:1≤W:=by dsimp [W];linarith [div_nonneg hB hU0.le]
  have hq:0<q:=by unfold q;exact div_pos (by linarith) hU0
  have hq1:q<1:=by unfold q;exact (div_lt_one hU0).mpr (by linarith)
  exact actualSplitRatePositive ρ W q hρ hW hq hq1

theorem actualFirstNativeAffineE1RadiiLinear432(L P R:ℕ)(κ:ℝ)(b:Fin 3→Fin 4→Fin 4→ℝ):
    actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P R) (actualFirstNativeAffineCoarseRadius432 L P R) κ b=
      (R:ℝ)*actualFirstNativeAffineE1Price432 L P (8*L+1) 4 κ b+
      actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P 0) (actualFirstNativeAffineCoarseRadius432 L P 0) κ b:=by
  rw [(actualFirstNativeAffineRadiiLinear432 L P R).1,(actualFirstNativeAffineRadiiLinear432 L P R).2]
  unfold actualFirstNativeAffineE1Price432 actualFirstNativeAffineRawPrice432 actualFirstNativeAffineCoarsePrice432
  push_cast
  ring

theorem actualFirstNativeAffineRadiiPriceTendsto432(L P:ℕ)(κ:ℝ)(b:Fin 3→Fin 4→Fin 4→ℝ)
    (a:ℝ)(ha:0<a)(C r:ℝ):
    Tendsto (fun R:ℕ=>Real.exp (-a*((R:ℝ)-r))*C*
      actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P R) (actualFirstNativeAffineCoarseRadius432 L P R) κ b) atTop (𝓝 0):=by
  let A:=actualFirstNativeAffineE1Price432 L P (8*L+1) 4 κ b
  let B:=actualFirstNativeAffineE1Price432 L P (actualFirstNativeAffineRawRadius432 L P 0) (actualFirstNativeAffineCoarseRadius432 L P 0) κ b
  have h1:Tendsto (fun R:ℕ=>(R:ℝ)*Real.exp (-a*(R:ℝ))) atTop (𝓝 0):=by
    simpa only [Real.rpow_one,Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h0:Tendsto (fun R:ℕ=>Real.exp (-a*(R:ℝ))) atTop (𝓝 0):=by
    simpa only [Real.rpow_zero,one_mul,Function.comp_def] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hA:=tendsto_const_nhds (x:=A*Real.exp (a*r)*C).mul h1
  have hB:=tendsto_const_nhds (x:=B*Real.exp (a*r)*C).mul h0
  have hs:=hA.add hB
  simp only [mul_zero,add_zero] at hs
  refine hs.congr' (Filter.Eventually.of_forall (fun R=>?_))
  dsimp only
  rw [actualFirstNativeAffineE1RadiiLinear432,
    show -a*((R:ℝ)-r)=-a*(R:ℝ)+a*r by ring,Real.exp_add]
  dsimp [A,B]
  ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeAffineRadiiGeometry432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeAffineRadiiLinear432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedHtreeRatePositive432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeAffineE1RadiiLinear432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeAffineRadiiPriceTendsto432
