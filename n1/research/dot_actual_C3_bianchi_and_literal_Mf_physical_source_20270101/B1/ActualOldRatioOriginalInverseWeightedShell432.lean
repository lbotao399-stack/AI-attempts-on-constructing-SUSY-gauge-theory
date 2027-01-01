import ActualOldRatioOriginalFullOwnWindowDecay432

/-! Actual same full slot set physical shell bounds BOTH rows
and columns of the non-symmetric original own-window array;
the pointwise bound does not assume its symmetry. Source-only. -/
namespace XuGap.ActualPhysicalWindowResidual851
open Matrix ActualPrincipalPathPower851 ActualNativeInverseShell851
  ActualNativeFaceSelectorBall851 ActualPhysicalWindowDecay851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]
variable {n:ℕ}[NeZero n]

def actualOldRatioInverseShellPrice432 (K a s L b:ℝ):ℝ:=
  K*Real.exp ((a-s)*b/L)*nativeShellConstant ((a-s)/L)

theorem actualOldRatioEntryDecayToPhysicalShell432
    (F:Matrix G G ℝ)(K a s L b:ℝ)(hK:0≤K)(hs:s<a)(hL:0<L)
    (d:G→G→ℝ)(hsym:∀i j,d i j=d j i)
    (anchor:G→Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))
    (hmetric:∀ x y,(nativeSupDist (anchor x) (anchor y):ℝ)≤L*d x y+b)
    (hEntry:∀i j,|F i j|≤K*Real.exp (-a*d i j)):
    rowCap (weightAbs d s F) (actualOldRatioInverseShellPrice432 K a s L b) ∧
      colCap (weightAbs d s F) (actualOldRatioInverseShellPrice432 K a s L b):=by
  have hp:∀i j,weightAbs d s F i j≤K*Real.exp (-(a-s)*d i j):=by
    intro i j
    unfold weightAbs
    calc
      _≤K*Real.exp (-a*d i j)*Real.exp (s*d i j):=
        mul_le_mul_of_nonneg_right (hEntry i j) (Real.exp_nonneg _)
      _=_:=by rw [mul_assoc,←Real.exp_add];congr 2;ring
  have hr:∀i,∑j:G,weightAbs d s F i j≤actualOldRatioInverseShellPrice432 K a s L b:=by
    intro i
    calc
      _≤∑j:G,K*Real.exp (-(a-s)*d i j):=Finset.sum_le_sum (fun j _=>hp i j)
      _≤_:=by
        rw [←Finset.mul_sum,actualOldRatioInverseShellPrice432,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (actualNativeMetricShell anchor orient hinj d (a-s) L b (sub_pos.mpr hs) hL hmetric i) hK
  have hc:∀j,∑i:G,weightAbs d s F i j≤actualOldRatioInverseShellPrice432 K a s L b:=by
    intro j
    calc
      _≤∑i:G,K*Real.exp (-(a-s)*d i j):=Finset.sum_le_sum (fun i _=>hp i j)
      _=∑i:G,K*Real.exp (-(a-s)*d j i):=Finset.sum_congr rfl (fun i _=>by rw [hsym i j])
      _≤_:=by
        rw [←Finset.mul_sum,actualOldRatioInverseShellPrice432,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (actualNativeMetricShell anchor orient hinj d (a-s) L b (sub_pos.mpr hs) hL hmetric j) hK
  exact ⟨(actualWeightPriceRow _ _ _ _).mp hr,(actualWeightPriceCol _ _ _ _).mp hc⟩

theorem actualOldRatioOriginalInverseWeightedShell432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(m M ρ B s L b:ℝ)
    (hm:0<m)(hM:m<M)(hρ:0<ρ)(hB:0≤B)(hL:0<L)
    (hFloor:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hCeil:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ)(hzero:∀i,d i i=0)(hd:∀i j,0≤d i j)
    (htri:∀i j k,d i j≤d i k+d k j)(hsym:∀i j,d i j=d j i)
    (hrow:∀i,∑j:G,weightAbs d ρ A i j≤B)
    (anchor:G→Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))
    (hmetric:∀ x y,(nativeSupDist (anchor x) (anchor y):ℝ)≤L*d x y+b)
    (hs:s<actualOldRatioInverseRate432 m M ρ B):
    let K:=actualOldRatioInverseShellPrice432 (actualOldRatioInversePrice432 m M ρ B)
      (actualOldRatioInverseRate432 m M ρ B) s L b
    (rowCap (weightAbs d s A⁻¹) K ∧ colCap (weightAbs d s A⁻¹) K) ∧
    (rowCap (weightAbs d s (actualRtilde A O 0)) K ∧
      colCap (weightAbs d s (actualRtilde A O 0)) K):=by
  let a:=actualOldRatioInverseRate432 m M ρ B
  let K0:=actualOldRatioInversePrice432 m M ρ B
  have hK:=actualOldRatioInversePriceNonnegative432 m M ρ B hm hM hρ hB
  exact ⟨actualOldRatioEntryDecayToPhysicalShell432 A⁻¹ K0 a s L b hK hs hL d hsym
      anchor orient hinj hmetric
        (actualOldRatioFullInverseEntryDecay432 A m M ρ B hm hM hρ hB hFloor hCeil
          d hzero hd htri hrow),
    actualOldRatioEntryDecayToPhysicalShell432 (actualRtilde A O 0) K0 a s L b hK hs hL d hsym
      anchor orient hinj hmetric
        (actualOldRatioOwnWindowEntryDecay432 A O m M ρ B hm hM hρ hB hFloor hCeil
          d hzero hd htri hrow)⟩

end
end XuGap.ActualPhysicalWindowResidual851
#print axioms XuGap.ActualPhysicalWindowResidual851.actualOldRatioOriginalInverseWeightedShell432
