import XuGap.OriginalShortPeriodicSiteCap851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable (N:ℕ)[NeZero N] {σ J T:Type*}[Fintype σ][Fintype J][Fintype T]
local notation "Site" => (Fin 4→ZMod N)
/-- Actual fine-embedded torus site with fixed internal spin/color
slot roster. The original connected occurrence length, not just
endpoint distance, controls locality of each true read. -/
theorem originalShortPeriodicReadHit851
    (K:(Site×σ)→J→T→ℂ)(d:(Site×σ)→J→T→ℝ)(ρ:ℝ)(hρ:0<ρ)
    (C:ℝ)(hC:0≤C)(hit:(Site×σ)→J→T→Site→Bool)
    (hLen:∀ i j t b,hit i j t b=true→
      (originalShortPeriodicLength851 N b i.1:ℝ)≤d i j t)
    (hRow:∀ i,∑ j,∑ t,‖K i j t‖*Real.exp (ρ*d i j t)≤C)(b:Site):
    originalShortEntryTotal851 (fun i j=>∑ t,if hit i j t b then K i j t else 0)≤
      C*((Fintype.card σ:ℝ)*originalShortSiteCap851 ρ):=by
  apply originalShortReadHit851 K d ρ hρ.le C _ hC hit
    (fun i b=>(originalShortPeriodicLength851 N b i.1:ℝ)) hLen hRow _ b
  intro b'
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (originalShortPeriodicSiteCap851 N b' ρ hρ) (by positivity)
#print axioms originalShortPeriodicReadHit851
end
end XuGap.NativeSchwartz
