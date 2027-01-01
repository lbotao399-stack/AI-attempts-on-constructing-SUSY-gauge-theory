import ActualOriginalE1APWilsonMode
import XuGap.ActualU1SignScalarU01
import XuGap.ActualU1PolarityConvergenceU01
import XuGap.FlatPolar
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact existing binomial sign series on a physical old AP
Fourier mode. The scalar H² mode identity is the only separate
Wilson/Clifford premise; it is not an assumed physical D inverse.
-/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open XuGap.ActualU1PolarityConvergenceU01 XuGap.OriginalMeasure
open scoped BigOperators Matrix Matrix.L2OpNorm
variable {n:ℕ}[NeZero n]

theorem actualOldRadialBinomial (s:ℝ)(hs:0<s)(hupper:s≤256):
    (1/16:ℝ)*bin (1-s/256)= (Real.sqrt s)⁻¹ := by
  let r:=1-s/256
  have hr:0≤r:=by dsimp [r]; linarith
  have hr':r<1:=by dsimp [r]; linarith
  have hb:=bin_sq r hr hr'
  have hn:=bin_nonneg r hr
  have hsqrt:0<Real.sqrt s:=Real.sqrt_pos.2 hs
  have hprod : ((Real.sqrt s)*(1/16*bin r))^2=1:=by
    rw [mul_pow,Real.sq_sqrt hs.le,mul_pow,hb,show 1-r=s/256 by dsimp [r]; ring]
    field_simp
  have hfact:((Real.sqrt s)*(1/16*bin r)-1)*
      ((Real.sqrt s)*(1/16*bin r)+1)=0:=by nlinarith [hprod]
  have hpos:0<(Real.sqrt s)*(1/16*bin r)+1:=by positivity
  have he:Real.sqrt s*(1/16*bin r)=1:=
    sub_eq_zero.mp ((mul_eq_zero.mp hfact).resolve_right (ne_of_gt hpos))
  apply (mul_left_cancel₀ (a:=Real.sqrt s) (ne_of_gt hsqrt))
  rw [mul_inv_cancel₀ (ne_of_gt hsqrt),he]

def actualOldMatrixModeRead (v:Slot n→ℂ):Op n→ₗ[ℂ](Slot n→ℂ) where
  toFun M:=M*ᵥv
  map_add' _ _:=Matrix.add_mulVec _ _ _
  map_smul' _ _:=Matrix.smul_mulVec_assoc _ _ _

theorem actualOldAPSlackPower (q:Fin 4→ℂ)(v:OldFiber→ℂ)
    (s:ℝ)(hH:(wilsonH (1:Config n))^2*ᵥactualOldAPMode q v=
      (s:ℂ) • actualOldAPMode q v)(j:ℕ):
    (slack (wilsonH (1:Config n)))^j*ᵥactualOldAPMode q v=
      (((1-s/256)^j:ℝ):ℂ) • actualOldAPMode q v := by
  have he:slack (wilsonH (1:Config n))*ᵥactualOldAPMode q v=
      ((1-s/256:ℝ):ℂ) • actualOldAPMode q v:=by
    rw [slack,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,hH]
    push_cast
    module
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [pow_succ,←Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,ih,smul_smul,pow_succ]
    push_cast
    rw [mul_comm]

/-- Exact radial factor on the true finite AP mode, directly
from the native sign series and binomial scalar identity. -/
theorem actualOldAPRadialMode (q:Fin 4→ℂ)(v:OldFiber→ℂ)(s:ℝ)
    (hs:0<s)(hupper:s≤256)
    (hH:(wilsonH (1:Config n))^2*ᵥactualOldAPMode q v=
      (s:ℂ) • actualOldAPMode q v)
    (hgap:‖slack (wilsonH (1:Config n))‖≤1023/1024):
    radial (1:Config n)*ᵥactualOldAPMode q v=
      ((Real.sqrt s)⁻¹:ℝ) • actualOldAPMode q v:=by
  let r:=1-s/256
  let w:=actualOldAPMode (n:=n) q v
  let E:=actualOldMatrixModeRead w
  have hseries:=polarity_series_summable (wilsonH (1:Config n)) hgap
  have hL:=hseries.hasSum.map E E.continuous_of_finiteDimensional
  have hterm:∀k:ℕ,E ((signCoeff k:ℂ) • slack (wilsonH (1:Config n))^k)=
      (signCoeff k*r^k:ℝ) • w :=by
    intro k
    change ((signCoeff k:ℂ) • slack (wilsonH (1:Config n))^k)*ᵥw=_
    rw [Matrix.smul_mulVec_assoc,actualOldAPSlackPower q v s hH,smul_smul]
    rfl
  have hr:‖r‖<1:=by
    rw [Real.norm_of_nonneg (show 0≤r by dsimp [r]; linarith)]
    dsimp [r]; linarith
  have hb:= (bin_summable r hr).of_norm.hasSum
  have hb' := hb.smul_const w
  have he:E (∑' k:ℕ,(signCoeff k:ℂ) • slack (wilsonH (1:Config n))^k)=
      bin r • w :=by
    simp_rw [hterm] at hL
    exact hL.unique hb'
  rw [radial,Matrix.smul_mulVec_assoc]
  change (1/16:ℂ) • E (∑' k:ℕ,(signCoeff k:ℂ) • slack (wilsonH (1:Config n))^k)=_
  rw [he]
  change (1/16:ℝ) • (bin r • w)=_
  rw [smul_smul,actualOldRadialBinomial s hs hupper]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldAPRadialMode
