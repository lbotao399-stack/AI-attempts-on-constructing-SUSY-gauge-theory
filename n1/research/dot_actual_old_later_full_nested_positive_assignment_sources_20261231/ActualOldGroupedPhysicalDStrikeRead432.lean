import ActualOldGroupedPhysicalDRead432
import Mathlib.Analysis.Calculus.SmoothSeries

/-! True original old physical Ddot in the fixed raw rotor.
The complete actual capped grouped derivative bank is summed
before the derivative is taken, with a common absolutely
summable actual path derivative envelope; native derivative
agreement only on the admitted original rotor neighborhood.
No derivative through a sector flag or a divided Pfaffian. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
open Filter
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldGroupedRotorEntry432 {k:ℕ}(U:Config n)(e:Link n)(a:Fin 3)
    (x y:Site n)(i j:OldFermionFiber)
    (d:ActualOldFullGroupedDegreeLabel432 n k)(τ:ℝ):ℂ:=
  actualOldTrueGroupedDPathCoeff ((colorRotation e a).flow.move τ U) x y
    (actualOldFullGroupedDegreeDecode432 d) i j

/-- Termwise differentiation of the ACTUAL completed grouped
raw path bank. The same all-real grouped extension is used
for all τ; the common positive path derivative price supplied
by the original block/placement bound remains a receipt in
this native source, not inferred from signed sum. -/
theorem actualOldGroupedRotorTsumDerivative432 {k:ℕ}
    (hBudget:actualOldGroupedBudget432 k<1)
    (U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(i j:OldFermionFiber)
    (p:ActualOldFullGroupedDegreeLabel432 n k→ℝ)(hp:Summable p)
    (hEach:∀d τ,HasDerivAt (actualOldGroupedRotorEntry432 U e a x y i j d)
      (deriv (actualOldGroupedRotorEntry432 U e a x y i j d) τ) τ)
    (hCap:∀d τ,‖deriv (actualOldGroupedRotorEntry432 U e a x y i j d) τ‖≤p d):
    HasDerivAt
      (fun τ=>∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        actualOldGroupedRotorEntry432 U e a x y i j d τ)
      (∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        deriv (actualOldGroupedRotorEntry432 U e a x y i j d) 0) 0:=by
  have hValue:∀τ,Summable (fun d:ActualOldFullGroupedDegreeLabel432 n k=>
      actualOldGroupedRotorEntry432 U e a x y i j d τ):=by
    intro τ
    have hSum:=actualOldFullGroupedDegree_summable432 k hBudget
      ((colorRotation e a).flow.move τ U) x y
    exact (actualOldGroupedDEntryCLM432 i j).summable hSum
  apply hasDerivAt_tsum <;> first |exact hEach |exact hp |exact hCap |exact hValue 0 |exact hValue

/-- The literal physical single-link strike equals the sum of
the actual grouped strike coefficients on the original weak
admitted rotor neighborhood. The native D identity half is
constant. Physical T_a=−(iPauli_a)/2 is retained exactly once. -/
theorem actualOldGroupedPhysicalDStrikeRead432 {k:ℕ}(hk:0<k)
    (hBudget:actualOldGroupedBudget432 k<1)
    (U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(i j:OldFermionFiber)
    (hAdmit:∀ᶠ τ in 𝓝 (0:ℝ),
      ‖slack (wilsonH ((colorRotation e a).flow.move τ U))‖≤1023/1024 ∧
      ∀v w:Site n,actualOldBlockHSsq
        (actualOldSiteBlock ((slack (wilsonH ((colorRotation e a).flow.move τ U)))^k) v w)
          ≤12*(1023/1024:ℝ)^(2*k))
    (p:ActualOldFullGroupedDegreeLabel432 n k→ℝ)(hp:Summable p)
    (hEach:∀d τ,HasDerivAt (actualOldGroupedRotorEntry432 U e a x y i j d)
      (deriv (actualOldGroupedRotorEntry432 U e a x y i j d) τ) τ)
    (hCap:∀d τ,‖deriv (actualOldGroupedRotorEntry432 U e a x y i j d) τ‖≤p d):
    (-1/2:ℂ)*deriv (fun τ=>overlap ((colorRotation e a).flow.move τ U) (x,i) (y,j)) 0=
      ∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x y
          (actualOldFullGroupedDegreeDecode432 d) i j:=by
  have hD:=actualOldGroupedRotorTsumDerivative432 hBudget U e a x y i j p hp hEach hCap
  have hEq:(fun τ=>overlap ((colorRotation e a).flow.move τ U) (x,i) (y,j))=ᶠ[𝓝 (0:ℝ)]
      (fun τ=>(1/2:ℂ)*(1:Op n) (x,i) (y,j)+
        ∑' d:ActualOldFullGroupedDegreeLabel432 n k,
          actualOldGroupedRotorEntry432 U e a x y i j d τ):=by
    filter_upwards [hAdmit] with τ hτ
    exact actualOldFullGroupedDRead432 hk hBudget
      ((colorRotation e a).flow.move τ U) x y i j hτ.1 hτ.2
  have hNative:HasDerivAt (fun τ=>overlap ((colorRotation e a).flow.move τ U) (x,i) (y,j))
      (∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        deriv (actualOldGroupedRotorEntry432 U e a x y i j d) 0) 0:=
    (hD.const_add ((1/2:ℂ)*(1:Op n) (x,i) (y,j))).congr_of_eventuallyEq hEq
  rw [hNative.deriv,←tsum_mul_left]
  rfl

end
end XuGap.ActualMicroscopicRowsU01
