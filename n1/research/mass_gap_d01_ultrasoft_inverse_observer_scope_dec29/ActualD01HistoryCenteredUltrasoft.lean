import XuGap.ActualD01HistoryUltrasoft
namespace XuGap.ActualD01HistoryCenteredUltrasoft
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01NativeInverse ActualD01PhysicalRowNorm
open ActualD01HistoryWindow ActualD01HistoryHighBound ActualD01HistoryUltrasoft
variable (r:ActualU1FiniteRegulator)
variable {Ω:Type*} [MeasurableSpace Ω] (h:HaarHistory r (Ω:=Ω))
/-- Literal original centered inverse susceptibility, with original vacuum density.
At singular overlap the original vacuum density vanishes; no inverse is used
as a physical propagation there. -/
def centeredSecondBudget (f:Ω → r.slots → ℂ) (ω:Ω):ℝ:=
  liftedVacuumDensity r h ω*‖rowEuc (f ω ᵥ*centeredInverse (h.links ω))‖^2
theorem centered_second_budget_nonneg (f:Ω → r.slots → ℂ) (ω:Ω):0≤centeredSecondBudget r h f ω:=
  mul_nonneg (lifted_vacuum_nonnegative r h ω) (sq_nonneg _)
/-- Native identity T=1+K and Euclidean triangle with original density.
No change to the original massless ensemble or inversion of a divided vacuum. -/
theorem full_inverse_budget_from_centered (f:Ω → r.slots → ℂ) (ω:Ω):
    fullInverseBudget r h f ω≤2*(liftedVacuumDensity r h ω*‖rowEuc (f ω)‖^2+centeredSecondBudget r h f ω) := by
  let U:=h.links ω
  have hmat:(overlap U)⁻¹=(1:Op r.geometry.n)+centeredInverse U:=by
    unfold centeredInverse
    abel
  have hrow:rowEuc (f ω ᵥ*(overlap U)⁻¹)=rowEuc (f ω)+rowEuc (f ω ᵥ*centeredInverse U):=by
    rw [hmat,Matrix.vecMul_add,Matrix.vecMul_one]
    ext i
    simp only [rowEuc_apply,PiLp.add_apply,Pi.add_apply]
  have htri:=norm_add_le (rowEuc (f ω)) (rowEuc (f ω ᵥ*centeredInverse U))
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsum:‖rowEuc (f ω)+rowEuc (f ω ᵥ*centeredInverse U)‖^2≤2*(‖rowEuc (f ω)‖^2+‖rowEuc (f ω ᵥ*centeredInverse U)‖^2):=by
    nlinarith [sq_nonneg (‖rowEuc (f ω)‖-‖rowEuc (f ω ᵥ*centeredInverse U)‖)]
  have hm:=mul_le_mul_of_nonneg_left hsum (lifted_vacuum_nonnegative r h ω)
  unfold fullInverseBudget centeredSecondBudget
  change liftedVacuumDensity r h ω*‖rowEuc (f ω ᵥ*(overlap U)⁻¹)‖^2≤_
  rw [hrow]
  nlinarith only [hm]
/-- A literal centered positive source moment plus row cap supplies the full
inverse budget required by the original ultrasoft bound. Integrability/measurability
premises are on this same history. -/
theorem integrated_full_from_centered (a β C P:ℝ) (ha:0<a) (_hb:0<β) (_hP:0≤P)
    (f:Ω → r.slots → ℂ) (hcap:∀ ω,‖rowEuc (f ω)‖≤Real.sqrt a*P)
    (hscale:a^2*P^2≤β)
    (hC:Integrable (centeredSecondBudget r h f) h.law)
    (hFm:AEStronglyMeasurable (fullInverseBudget r h f) h.law)
    (hM:(∫ ω,centeredSecondBudget r h f ω ∂h.law)≤C*β/a):
    Integrable (fullInverseBudget r h f) h.law ∧
    (∫ ω,fullInverseBudget r h f ω ∂h.law)≤2*(1+C)*β/a := by
  let w:=fun ω=>2*((a*P^2)*liftedVacuumDensity r h ω+centeredSecondBudget r h f ω)
  have hi:Integrable (fun ω=>(a*P^2)*liftedVacuumDensity r h ω) h.law:=
    (lifted_vacuum_integrable r h).const_mul _
  have hw:Integrable w h.law:=(hi.add hC).const_mul _
  have hle:∀ ω,fullInverseBudget r h f ω≤w ω:=by
    intro ω
    apply (full_inverse_budget_from_centered r h f ω).trans
    have hs:=pow_le_pow_left₀ (norm_nonneg _) (hcap ω) 2
    rw [mul_pow,Real.sq_sqrt ha.le] at hs
    have hm:=mul_le_mul_of_nonneg_left hs (lifted_vacuum_nonnegative r h ω)
    dsimp [w]
    nlinarith only [hm]
  have hfI:Integrable (fullInverseBudget r h f) h.law:=by
    apply hw.mono' hFm
    filter_upwards [] with ω
    rw [Real.norm_of_nonneg (full_inverse_budget_nonneg r h f ω)]
    exact hle ω
  refine ⟨hfI,?_⟩
  have hs:a*P^2≤β/a:=by
    apply (le_div_iff₀ ha).2
    nlinarith only [hscale]
  calc
    _≤∫ ω,w ω ∂h.law:=integral_mono hfI hw hle
    _=2*(a*P^2+(∫ ω,centeredSecondBudget r h f ω ∂h.law)):=by
      dsimp [w]
      rw [integral_const_mul,integral_add hi hC,integral_const_mul,lifted_vacuum_integral_one r h,mul_one]
    _≤2*(β/a+C*β/a):=by nlinarith only [hs,hM]
    _=_:=by ring
#print axioms centered_second_budget_nonneg
#print axioms full_inverse_budget_from_centered
#print axioms integrated_full_from_centered
end
end XuGap.ActualD01HistoryCenteredUltrasoft
