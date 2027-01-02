import ActiveLaw.Partition

/-! Affine substitution as equality of measures, including the full Jacobian and the original Gaussian denominator. No integrability hypothesis on a later observable enters this identity. -/
namespace XuGap.ActiveLaw
noncomputable section
open scoped BigOperators

open Matrix MeasureTheory Filter Topology
open WindowLog (Split)
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C : Matrix G G ℝ} {s : Finset G} {g : ℝ} {z : G → ℝ}

theorem transport {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {w : Y → ENNReal} (hw : Measurable w) :
    Measure.map f (μ.withDensity (w ∘ f)) = (Measure.map f μ).withDensity w := by
  ext s hs
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    setLIntegral_map hs hw hf]
  rfl

omit [DecidableEq G] in
theorem jacobian (hg : 0 < g) (x : G → ℝ) :
    Measure.map (fun z : G → ℝ => x + g • z) volume =
      (ENNReal.ofReal (g ^ Fintype.card G))⁻¹ • volume := by
  change Measure.map ((fun z : G → ℝ => x + z) ∘ (fun z => g • z)) volume = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),Measure.map_addHaar_smul _ hg.ne',
    Module.finrank_pi,abs_of_pos (by positivity),ENNReal.ofReal_inv_of_pos (by positivity),
    Measure.map_smul,map_add_left_eq_self]

omit [DecidableEq G] in
theorem substitute (hg : 0 < g) (x : G → ℝ) {w : (G → ℝ) → ENNReal} (hw : Measurable w) :
    volume.withDensity w = ENNReal.ofReal (g ^ Fintype.card G) •
      Measure.map (fun z => x + g • z) (volume.withDensity (fun z => w (x + g • z))) := by
  rw [show (fun z => w (x + g • z)) = w ∘ (fun z => x + g • z) from rfl,transport _ (f := fun z => x + g • z) (by fun_prop) hw,
    jacobian hg,withDensity_smul_measure,smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_smul]

omit [DecidableEq G] in
theorem density_measurable (Q : Matrix G G ℝ) :
    Measurable (originalGaussianDensity944 Q) := by
  unfold originalGaussianDensity944
  have e := originalRealQuadraticMeas944 Q
  fun_prop

theorem reweight (p : A.PosDef) {f : (G → ℝ) → ENNReal} (e : Measurable f) :
    volume.withDensity (originalGaussianDensity944 A * f) =
      ENNReal.ofReal (originalGaussianPartition944 A) •
        (originalGaussianMeasure944 A).withDensity f := by
  rw [originalGaussianMeasure944,withDensity_smul_measure,smul_smul,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
      (originalGaussianPartitionPositive944 A p)).ne' ENNReal.ofReal_ne_top,one_smul,
    withDensity_mul _ (density_measurable A) e]

theorem change (c : C.PosDef) (hg : 0 < g) (x : G → ℝ)
    {w f : (G → ℝ) → ENNReal} (hw : Measurable w) (hf : Measurable f)
    (e : ∀ z, w (x + g • z) = originalGaussianDensity944 C⁻¹ z * f z) :
    volume.withDensity w =
      ENNReal.ofReal (Real.sqrt (2*Real.pi*g^2)^Fintype.card G * Real.sqrt C.det) •
        Measure.map (fun z => x + g • z) ((originalGaussianMeasure944 C⁻¹).withDensity f) := by
  have a : (fun z => w (x + g • z)) = originalGaussianDensity944 C⁻¹ * f := funext e
  rw [substitute hg x hw,a,reweight c.inv hf,Measure.map_smul,smul_smul,
    ← ENNReal.ofReal_mul (by positivity),prefactor c hg]

end
end XuGap.ActiveLaw
#print axioms XuGap.ActiveLaw.transport
#print axioms XuGap.ActiveLaw.jacobian
#print axioms XuGap.ActiveLaw.substitute
#print axioms XuGap.ActiveLaw.density_measurable
#print axioms XuGap.ActiveLaw.reweight
#print axioms XuGap.ActiveLaw.change
