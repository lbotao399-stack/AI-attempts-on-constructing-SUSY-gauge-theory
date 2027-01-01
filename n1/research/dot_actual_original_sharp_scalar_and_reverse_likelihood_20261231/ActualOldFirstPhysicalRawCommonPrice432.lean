import ActualOldPhysicalForceCommonMarkEnvelope432
import ActualOldFirstFiniteBirthBasisBank432

/-! Single literal actual first finite birth raw mark price
on complete E1/E2/force roster at fixed physical h. Protected
clover scale τ=t; exceptional actual local clover may use
τ=2 and original owner reserve for lost t. Other role
prices and true structural component mask remain separate.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k J:ℕ}[NeZero n]

/-- General actual common clover magnitude scale τ for a
fixed genuine selected chart domain. The physical t in E1
normalization is unchanged. -/
def actualOldFiniteE1ScaledCommonPrice432(h t τ:ℝ)(x:Site n)
    (p:ActualOldFiniteE1Label432 n k J):ℝ:=
  (32*τ/(h*t))*actualOldGroupedSignCommonGeometryPrice432 x p.2.2.1.1
    (actualOldFiniteDegree432 p.2.2.2)

theorem actualOldFiniteE1ScaledCommonPrice_bound432
    (β h t τ:ℝ)(hh:0<h)(ht:0<t)(hτ:0≤τ)(U:Config n)(x:Site n)(α:Fin 2)
    (p:ActualOldFiniteE1Label432 n k J)
    (hLeaf:∀ρ σ q:Fin 4,‖holonomy U x (cloverLeaves ρ σ q)-1‖≤τ):
    ‖actualOldEquationPathCoeff β h t U x α (actualOldFiniteE1Equation432 p)‖≤
      actualOldFiniteE1ScaledCommonPrice432 h t τ x p:=by
  rcases p with ⟨a,b,i,d⟩
  unfold actualOldFiniteE1ScaledCommonPrice432 actualOldFiniteE1Equation432 actualOldEquationPathCoeff
  split
  · simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hh ht)]
    calc
      _≤(2/(h*t))*(16*τ)*actualOldGroupedSignCommonGeometryPrice432 x i.1
        (actualOldFiniteDegree432 d):=by
          gcongr
          · exact actualOldCurvatureSpinEntryBound432 U x a τ hτ hLeaf _ _
          · exact (actualOldGroupedDEntryPrice432 U x i.1 (actualOldFiniteDegree432 d)
              (originalPlusIndex b,a) i.2).trans
                (actualOldGroupedSignCommonGeometryPrice_bound432 U x i.1 (actualOldFiniteDegree432 d))
      _=_:=by ring
  · simp
    have hp:0≤actualOldGroupedSignCommonGeometryPrice432 x i.1 (actualOldFiniteDegree432 d):=
      (norm_nonneg _).trans (actualOldGroupedSignCommonGeometryPrice_bound432 U x i.1 (actualOldFiniteDegree432 d))
    positivity

end
end XuGap.ActualMicroscopicRowsU01

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{k J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}

/-- Actual decode remains the literal original RawMark label,
not a synthetic coefficient. E1, E2 grouped and actual force
branches use common local price on the exact original chart.
U0 appears only for geometry proof indexing. -/
def actualOldFirstPhysicalRawCommonPrice432
    (U0:Config N.val)(β h t τ Ccollar:ℝ):
    ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J)→ℝ
  | .inl p=>actualOldFiniteE1ScaledCommonPrice432 h t τ x p
  | .inr (.inl p)=>actualOldFiniteE2EquationCommonPrice432 U0 β h t x p
  | .inr (.inr (i,c))=>actualOldPhysicalForceCommonMarkPrice432 D β h t Ccollar i c

theorem actualOldFirstPhysicalRawCommonPrice_bound432
    (hn:1<N.val)(U U0:Config N.val)(β h t τ Ccollar t0:ℝ)
    (hβ:0<β)(hh:0<h)(ht:0<t)(hτ:0≤τ)(hT0:t0≤t)
    (hFlag:D.flags=actualOldStartupFlags432 t0 U)
    (hLeaf:∀ρ σ q:Fin 4,‖holonomy U x (cloverLeaves ρ σ q)-1‖≤τ)
    (hCollar:ActualOldProtectedCollarPrice432 D β t Ccollar U)(α:Fin 2)
    (p:ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J)):
    ‖actualOldCompleteRawMarkLocal432 β h t U α (actualOldFirstFiniteMarkDecode432 D p)‖≤
      actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p:=by
  rcases p with p|p|⟨i,c⟩
  · exact actualOldFiniteE1ScaledCommonPrice_bound432 β h t τ hh ht hτ U x α p hLeaf
  · exact actualOldFiniteE2EquationCommonPrice_bound432 U U0 β h t hβ hh ht x α p
  · exact actualOldPhysicalForceCommonMarkPrice_bound432 D hn β h t Ccollar hβ hh ht t0 hT0 U hFlag α hCollar i c

end
end Step17Source.Occupied.Marked
