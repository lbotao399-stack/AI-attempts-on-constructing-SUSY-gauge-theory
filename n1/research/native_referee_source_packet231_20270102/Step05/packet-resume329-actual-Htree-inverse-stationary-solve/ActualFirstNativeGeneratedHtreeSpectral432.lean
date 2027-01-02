import ActualFirstNativeLtreeWeightedCap432
import ActualFirstGeneratedNativeHtreeFloor432
import ActualFirstNativeSymmetricSchurUpper432

/-! Actual generated native Htree spectral sandwich from its own
literal physical before-period floor and weighted Ltree row/col
upper, no independent ellipticity or inverse hypothesis. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance (F:ActualAuxiliaryForestPaths (N*2).val):DecidableEq ↥(actualFirstNativeTreeActive432 N F):=Classical.decEq _

def actualFirstNativeGeneratedHtreeLower432(L P:ℕ)(κ:ℝ):ℝ:=
    (1+actualFirstNativeHtreeFloorConstant432 L P (24*L+5) κ)⁻¹

def actualFirstNativeHtreeWeightBudget432(L P:ℕ)(κ ρ:ℝ):ℝ:=
    (actualFirstNativeLtreeWeightCost432 L P κ ρ)^2

theorem actualFirstNativeHtreeFloorConstantNonneg432(L P:ℕ)(κ:ℝ):
    0≤actualFirstNativeHtreeFloorConstant432 L P (24*L+5) κ:=by
  unfold actualFirstNativeHtreeFloorConstant432
  positivity

theorem actualFirstNativeHtreeWeightedCap432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)(P:ℕ)(hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ ρ:ℝ)(hρ:0≤ρ):
    rawTopNativeRectCap432 (fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1)
      (fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1)
      ρ (actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F) (actualFirstNativeHtreeWeightBudget432 L P κ ρ):=by
  let A:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  let a:=fun r:ActualFirstNativeUncutRow432 N M=>toNativeSite (actualFirstNativeUncutRowAnchor432 N M L hL hNM cutF cutN r)
  let b:=fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1
  let K:=actualFirstNativeLtreeWeightCost432 L P κ ρ
  have hA:=actualFirstNativeLtreeWeightedCap432 N M L J hL hNM cutF cutN S F P hPatch κ ρ hρ
  change rawTopNativeRectCap432 a b ρ A K at hA
  change rawTopNativeRectCap432 b b ρ (Aᵀ*A) (K^2)
  rw [pow_two]
  exact rawTopNativeRectCapProduct432 b a b ρ hρ Aᵀ A K K (rawTopNativeRectCapTranspose432 a b ρ A K hA) hA

theorem actualFirstNativeGeneratedHtreeSpectral432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (P:ℕ)(hPeriod:2*actualFirstNativeFloorRadius432 L P (24*L+5)<(N*2).val)
    (hPatch:∀h x i,|(S h).lift x i|≤(P:ℤ))
    (κ:ℝ)(hκ:0<κ)(ρ:ℝ)(hρ:0≤ρ):
    let F:=actualFirstPermittedGeneratedNativeForest432 N M L hL hNM cutF cutN hardTag midTag
    let A:=actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F
    let m:=actualFirstNativeGeneratedHtreeLower432 L P κ
    let B:=actualFirstNativeHtreeWeightBudget432 L P κ ρ
    (A-m•(1:Matrix ↥(actualFirstNativeTreeActive432 N F) ↥(actualFirstNativeTreeActive432 N F) ℝ)).PosSemidef ∧
      ((B+2)•(1:Matrix ↥(actualFirstNativeTreeActive432 N F) ↥(actualFirstNativeTreeActive432 N F) ℝ)-A).PosSemidef:=by
  classical
  intro F A m B
  let C:=actualFirstNativeHtreeFloorConstant432 L P (24*L+5) κ
  have hC:0≤C:=actualFirstNativeHtreeFloorConstantNonneg432 L P κ
  have hm:0<m:=by change 0<(1+C)⁻¹;positivity
  have hB:0≤B:=by unfold B actualFirstNativeHtreeWeightBudget432;positivity
  have hCap:=actualFirstNativeHtreeWeightedCap432 N M L J hL hNM cutF cutN S F P hPatch κ ρ hρ
  let a:=fun j:↥(actualFirstNativeTreeActive432 N F)=>toNativeSite j.val.1.1
  change rawTopNativeRectCap432 a a ρ A B at hCap
  have hrow(i:↥(actualFirstNativeTreeActive432 N F)):∑j,|A i j|≤B:=
    (Finset.sum_le_sum (fun j _=>le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity:0≤ρ*dist (a i) (a j))))).trans (hCap.2.1 i)
  have hcol(j:↥(actualFirstNativeTreeActive432 N F)):∑i,|A i j|≤B:=
    (Finset.sum_le_sum (fun i _=>le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity:0≤ρ*dist (a i) (a j))))).trans (hCap.2.2 j)
  let R0:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  have hAh:A.IsHermitian:=by
    change (R0ᵀ*R0).IsHermitian
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.posSemidef_conjTranspose_mul_self (actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F)).isHermitian
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hAh.sub (Matrix.isHermitian_one.smul (show star m=m from rfl)),?_⟩
    intro x
    have hF:=actualFirstGeneratedNativeHtreeFloor432 N M L J hL hNM cutF cutN S hardTag midTag P hPeriod hPatch κ hκ x
    change ∑i,x i^2≤C*(x⬝ᵥ(A*ᵥx)) at hF
    have hx:0≤∑i,x i^2:=by positivity
    have hq:0≤x⬝ᵥ(A*ᵥx):=by
      change 0≤x⬝ᵥ((R0ᵀ*R0)*ᵥx)
      rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
      unfold dotProduct
      simp_rw [←pow_two]
      positivity
    have hml:m*(∑i,x i^2)≤x⬝ᵥ(A*ᵥx):=by
      change (1+C)⁻¹*(∑i,x i^2)≤_
      rw [←div_eq_inv_mul]
      exact (div_le_iff₀ (by positivity:(0:ℝ)<1+C)).mpr (by nlinarith only [hF,hq])
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have he:x⬝ᵥx=∑i,x i^2:=by unfold dotProduct;simp_rw [pow_two]
    rw [he]
    linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.smul (show star (B+2)=B+2 from rfl)).sub hAh,?_⟩
    intro x
    have hQ:=actualFirstSymmetricSchurQuadUpper432 A B hrow hcol x
    have hx:0≤∑i,x i^2:=by positivity
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    have he:x⬝ᵥx=∑i,x i^2:=by unfold dotProduct;simp_rw [pow_two]
    rw [he]
    nlinarith only [hQ,hx]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeGeneratedHtreeSpectral432
