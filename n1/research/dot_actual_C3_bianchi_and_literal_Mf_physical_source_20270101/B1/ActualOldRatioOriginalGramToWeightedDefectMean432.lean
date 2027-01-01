import ActualOldRatioOriginalInverseWeightedShell432
import ActualOldRatioWindowDecayToSymAndMean432

/-! Original actual Gram-to-ratio weighted defect, no independently
supplied inverse/Rtilde prices. Literal full A/O/j. Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPrincipalPathPower851 ActualNativeInverseShell851 ActualNativeFaceSelectorBall851
  ActualPhysicalWindowDecay851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]
variable {n:ℕ}[NeZero n]

theorem actualOldRatioWeightCapSymmetric432
    (d:G→G→ℝ)(ρ B:ℝ)(A:Matrix G G ℝ)
    (hsym:∀i j,d i j=d j i)(hA:A.PosDef)
    (hrow:∀i,∑j:G,weightAbs d ρ A i j≤B):
    rowCap (weightAbs d ρ A) B ∧ colCap (weightAbs d ρ A) B:=by
  have he:∀i j,A i j=A j i:=by
    intro i j
    have hh:=congrArg (fun X:Matrix G G ℝ=>X i j) hA.1
    simpa [Matrix.conjTranspose_apply,eq_comm] using hh
  have hr:rowCap (weightAbs d ρ A) B:=(actualWeightPriceRow _ _ _ _).mp hrow
  refine ⟨hr,?_⟩
  intro j
  simpa only [weightAbs,he _ j,hsym _ j] using hr j

theorem actualOldRatioInverseShellPriceNonnegative432(K a s L b:ℝ)
    (hK:0≤K)(hs:s<a)(hL:0<L):
    0≤actualOldRatioInverseShellPrice432 K a s L b:=by
  unfold actualOldRatioInverseShellPrice432 nativeShellConstant
  have h:0≤∑' k:ℕ,256*(1+(k:ℝ))^4*Real.exp (-((a-s)/L)*k):=
    tsum_nonneg (fun k=>by positivity)
  positivity

theorem actualOldRatioOriginalGramToWeightedDefectMean432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(j:G→ℝ)
    (m M ρ B s R L b J:ℝ)(hm:0<m)(hM:m<M)(hρ:0<ρ)(hB:0≤B)(hJ:0≤J)
    (hs:0≤s)(h2s:2*s≤ρ)(hrate:2*s<actualOldRatioInverseRate432 m M ρ B)(hL:0<L)
    (hFloor:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hCeil:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ)(hzero:∀i,d i i=0)(hd:∀i j,0≤d i j)
    (htri:∀i j k,d i j≤d i k+d k j)(hsym:∀i j,d i j=d j i)
    (hrow:∀i,∑j:G,weightAbs d ρ A i j≤B)
    (anchor:G→Site n)(orient:G→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:G=>(anchor p,orient p)))
    (hmetric:∀ x y,(nativeSupDist (anchor x) (anchor y):ℝ)≤L*d x y+b)
    (hmargin:∀i j,j∉O.patch i→R≤d j i)(hj:∀x,|j x|≤J):
    let K:=actualOldRatioInverseShellPrice432 (actualOldRatioInversePrice432 m M ρ B)
      (actualOldRatioInverseRate432 m M ρ B) s L b
    let K2:=actualOldRatioInverseShellPrice432 (actualOldRatioInversePrice432 m M ρ B)
      (actualOldRatioInverseRate432 m M ρ B) (2*s) L b
    let ε:=Real.exp (-s*R)*(B*K2)
    let δ:=(ε+B*ε*K)/2
    (rowCap (weightAbs d s (A*actualSymCovariance A O-1)) δ ∧
      colCap (weightAbs d s (A*actualSymCovariance A O-1)) δ) ∧
    (∀x,|(A *ᵥ actualFullMean A O j+j) x|≤B*ε*K*J):=by
  let a:=actualOldRatioInverseRate432 m M ρ B
  let K0:=actualOldRatioInversePrice432 m M ρ B
  let K:=actualOldRatioInverseShellPrice432 K0 a s L b
  let K2:=actualOldRatioInverseShellPrice432 K0 a (2*s) L b
  have hA:=actualPositiveFromFloor A m hm hFloor
  have hK0:=actualOldRatioInversePriceNonnegative432 m M ρ B hm hM hρ hB
  have hs':s<a:=by dsimp [a];linarith
  have hK:=actualOldRatioInverseShellPriceNonnegative432 K0 a s L b hK0 hs' hL
  have hK2:=actualOldRatioInverseShellPriceNonnegative432 K0 a (2*s) L b hK0 hrate hL
  have hI:=actualOldRatioOriginalInverseWeightedShell432 A O m M ρ B s L b hm hM hρ hB hL
    hFloor hCeil d hzero hd htri hsym hrow anchor orient hinj hmetric hs'
  have hI2:=actualOldRatioOriginalInverseWeightedShell432 A O m M ρ B (2*s) L b hm hM hρ hB hL
    hFloor hCeil d hzero hd htri hsym hrow anchor orient hinj hmetric hrate
  have hA0:=actualOldRatioWeightCapSymmetric432 d ρ B A hsym hA hrow
  have hA2:=actualOldRatioWeightCapLowerRate432 d (2*s) ρ B h2s hd A hA0
  exact actualOldRatioWindowDecayToSymAndMean432 A hA O j d s R B K2 K J hs hB hK2 hK hJ
    htri hsym hd hmargin hA2 hI2.2 hI.1 hj

end
end XuGap.ActualSelectedWindowMean851
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalGramToWeightedDefectMean432
