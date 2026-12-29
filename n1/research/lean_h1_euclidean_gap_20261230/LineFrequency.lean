import ShiftNull
import EnergyDensity

/-!
# Frequency of a boosted four-momentum on a line

The original translation convention uses a plus sign in the exponent.
Exclude zero energy after the boost, so the pullback estimate holds
pointwise on the entire symbol space, even outside the forward cone.
-/
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap

def lineFrequency (x p : FourMomentum) : ℝ :=
  x.1*p.1 + ⟪x.2,p.2⟫_ℝ

theorem frequency_cont (x : FourMomentum) : Continuous (lineFrequency x) :=
  (continuous_const.mul continuous_fst).add (continuous_const.inner continuous_snd)

theorem frequency_boost (x p : FourMomentum) (n : Spatial) (u : ℝ) :
    lineFrequency x (rapidityMap n u p) =
      (u*((p.1-⟪p.2,n⟫_ℝ)*(x.1-⟪x.2,n⟫_ℝ)) +
      (p.1+⟪p.2,n⟫_ℝ)*(x.1+⟪x.2,n⟫_ℝ)/u)/2 +
      (⟪x.2,p.2⟫_ℝ - ⟪p.2,n⟫_ℝ * ⟪x.2,n⟫_ℝ) := by
  simp only [lineFrequency,rapidityMap,inner_add_right,real_inner_smul_right]
  simp only [div_eq_mul_inv]
  ring

theorem boost_line_null (x p : FourMomentum) (n : Spatial)
    (hm : x.1 - ⟪x.2,n⟫_ℝ ≠ 0) (hp : x.1 + ⟪x.2,n⟫_ℝ ≠ 0)
    {s : Set ℝ} (hs : volume s = 0) :
    volume {u : ℝ | 0 < u ∧ (rapidityMap n u p).1 ≠ 0 ∧
      lineFrequency x (rapidityMap n u p) ∈ s} = 0 := by
  by_cases h : p.1-⟪p.2,n⟫_ℝ ≠ 0 ∨ p.1+⟪p.2,n⟫_ℝ ≠ 0
  · have d := rapidity_shift_null ((p.1-⟪p.2,n⟫_ℝ)*(x.1-⟪x.2,n⟫_ℝ))
      ((p.1+⟪p.2,n⟫_ℝ)*(x.1+⟪x.2,n⟫_ℝ)) (⟪x.2,p.2⟫_ℝ - ⟪p.2,n⟫_ℝ * ⟪x.2,n⟫_ℝ)
      (h.imp (fun e => mul_ne_zero e hm) (fun e => mul_ne_zero e hp)) hs
    refine measure_mono_null ?_ d
    rintro u ⟨hu,_,hz⟩
    rw [frequency_boost] at hz
    exact ⟨hu,hz⟩
  push_neg at h
  have zero (u : ℝ) : (rapidityMap n u p).1 = 0 := by
    simp only [rapidityMap,h.1,h.2,mul_zero,zero_div,add_zero]
  simp only [zero,ne_eq,not_true_eq_false,false_and,and_false,setOf_false]
  simp

theorem lifted_boost_measurable (n : Spatial) :
    Measurable (fun z : FourMomentum × ℝ => rapidityMap n z.2 z.1) := by
  have hl : Measurable (fun z : FourMomentum × ℝ => ⟪z.1.2,n⟫_ℝ) :=
    (continuous_fst.snd.inner continuous_const).measurable
  have hE : Measurable (fun z : FourMomentum × ℝ => z.1.1) := measurable_fst.fst
  have c := ((((hE.add hl).div measurable_snd).sub
    (measurable_snd.mul (hE.sub hl))).div_const 2).sub hl
  exact (measurable_boost_energy n).prodMk (measurable_fst.snd.add (c.smul measurable_const))

#print axioms XuGap.lineFrequency
#print axioms XuGap.frequency_cont
#print axioms XuGap.frequency_boost
#print axioms XuGap.boost_line_null
#print axioms XuGap.lifted_boost_measurable
end XuGap
