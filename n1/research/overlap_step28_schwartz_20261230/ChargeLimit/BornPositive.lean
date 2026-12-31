import ChargeLimit.BornSupport

/-! The inverse eighth power has a strictly positive finite smear
over the reflected ordered pair. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open Complex

def density (g : Test) (p : Space × Space) : ℝ :=
  (g (theta p.1)).re * (g p.2).re * (‖sep p‖^8)⁻¹

def size (g : Test) : ℝ := ∫ p, density g p

lemma density_eq (hg : Free.Probe g) (p : Space × Space) :
    Free.weight g p * rad 4 (sep p) = (density g p:ℂ) := by
  rw [Free.weight,reflect_apply,hg.value (theta p.1),hg.value p.2,rad,radius,← pow_mul]
  simp [density]

lemma density_regular (hg : Free.Probe g) :
    Continuous (density g) ∧ HasCompactSupport (density g) := by
  refine compact_piece hg ?_ ?_
  · intro p hp
    have hn := sep_ne hg hp
    have he : density g = fun q => (Free.weight g q * rad 4 (sep q)).re :=
      funext fun q => by rw [density_eq hg,Complex.ofReal_re]
    rw [he]
    exact continuous_re.continuousAt.comp
      ((Free.weight_continuous g).continuousAt.mul
        ((rad_smooth hn 4).continuousAt.comp sep.continuous.continuousAt))
  intro p hp
  apply Complex.ofReal_injective
  rw [← density_eq hg,Free.weight_support hp,zero_mul,Complex.ofReal_zero]

theorem size_pos (hg : Free.Probe g) : 0 < size g := by
  obtain ⟨hc,hk⟩ := density_regular hg
  obtain ⟨x,hx⟩ := hg.positive
  apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x:=(theta x,x)) hk
  · intro p
    have ha := hg.nonneg (theta p.1)
    have hb := hg.nonneg p.2
    change 0 ≤ density g p
    unfold density
    positivity
  have ha : g x ≠ 0 := by intro h; simp [h] at hx
  have hb : reflect g (theta x) ≠ 0 := by simpa [reflect_apply,theta_twice] using ha
  have hp : (theta x,x) ∈ Free.region g :=
    ⟨subset_tsupport _ hb,subset_tsupport _ ha⟩
  have hn := norm_pos_iff.mpr (sep_ne hg hp)
  simp only [density,theta_twice]
  positivity

theorem size_eq (hg : Free.Probe g) :
    (∫ p, Free.weight g p * rad 4 (sep p)) = (size g:ℂ) := by
  simp_rw [density_eq hg,integral_complex_ofReal,size]

end ChargeLimit.Born
