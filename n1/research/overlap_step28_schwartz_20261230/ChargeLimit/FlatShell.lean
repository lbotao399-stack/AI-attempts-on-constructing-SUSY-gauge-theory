import ChargeLimit.FlatPrimitive

/-! The spatial derivative of a dilated window has L¹ mass of
order R². Its support escapes every fixed collision set. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

variable {r : ℝ}

structure Annular (χ : Profile) (r : ℝ) : Prop where
  inner : 0 < r
  cont : Continuous χ
  compact : HasCompactSupport χ
  away : ∀ z, ‖z‖ < r → χ z = 0

structure Remote (j : Current) (ρ : ℝ) (m : ℕ) (D : ℝ) : Prop where
  cost : 0 ≤ D
  cont : ∀ t z, ρ ≤ ‖z‖ → ContinuousAt (Function.uncurry j) (t,z)
  far : ∀ z, ρ ≤ ‖z‖ → Jet m (fun t => j t z) (Icc 0 (↑m+1)) D

def weight (χ : Profile) (R : ℝ) (z : Space) := R⁻¹ * scale χ R z

lemma weight_mass (χ : Profile) (hR : 0 < R) :
    mass (weight χ R) = mass χ * R^2 := by
  have he : mass (weight χ R) = R⁻¹ * mass (scale χ R) := by
    simp only [mass,weight,abs_mul,abs_of_pos (inv_pos.mpr hR),integral_const_mul]
  rw [he,scale_mass χ hR]
  field_simp

namespace Annular
variable (d : Annular χ r)
include d

lemma outside {z : Space} (hz : z ∈ tsupport χ) : r ≤ ‖z‖ := by
  have he : Function.support χ ⊆ {u | r ≤ ‖u‖} :=
    fun u hu => le_of_not_gt fun h => hu (d.away _ h)
  exact closure_minimal he (isClosed_le continuous_const continuous_norm) hz

lemma scaled (hR : 0 < R) : Annular (weight χ R) (R*r) := by
  have hc : Continuous (scale χ R) :=
    d.cont.comp (show Continuous (fun x : Space => R⁻¹ • x) by fun_prop)
  have hk : HasCompactSupport (scale χ R) := d.compact.comp_smul (inv_ne_zero hR.ne')
  refine ⟨mul_pos hR d.inner,continuous_const.mul hc,hk.mul_left (f:=fun _ => R⁻¹),
    fun z hz => ?_⟩
  have hi : ‖R⁻¹ • z‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),inv_mul_lt_iff₀ hR]
    exact hz
  rw [weight,scale,d.away _ hi,mul_zero]

lemma band (e : Remote j ρ m D) (hρ : ρ ≤ r) : Band χ j m D := by
  refine ⟨d.cont,d.compact,e.cost,?_,fun z hz => e.far z (hρ.trans (d.outside hz))⟩
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hp : p.2 ∈ tsupport χ
  · exact (d.cont.comp continuous_snd).continuousAt.mul
      (e.cont p.1 p.2 (hρ.trans (d.outside hp)))
  · refine (continuousAt_const (y:=(0:ℝ))).congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds hp)] with q hq
    rw [image_eq_zero_of_notMem_tsupport (show q.2 ∉ tsupport χ from hq),zero_mul]

end Annular
end ChargeLimit.Flat
