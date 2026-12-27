import XuGap.ConeDensity

/-!
# Fubini on symmetry and momentum before choosing the stabilizer
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {P R G : Type*} [MeasurableSpace P] [TopologicalSpace R]
    [Group G] [MeasurableSpace G] {μ : Measure P} {s : P → R → ℝ}

/-- The quadratic spectral measure for test v is pushed to that for the
transformed test. No invariance of the scalar control measure is assumed. -/
structure SpectralOrbit (G : Type*) [Group G] [MeasurableSpace G]
    (μ : Measure P) (s : P → R → ℝ) where
  act : G → P ≃ᵐ P
  row : G → R → R
  act_mul : ∀ g h p, act (g*h) p = act g (act h p)
  row_mul : ∀ g h v, row (g*h) v = row g (row h v)
  nonneg : ∀ p v, 0 ≤ s p v
  cont : ∀ p, Continuous (s p)
  cr : ∀ g, Continuous (row g)
  base : ∀ v, Measurable fun p => s p v
  joint : ∀ v, Measurable fun x : G × P => s (act x.1 x.2) (row x.1 v)
  cov : ∀ g v, (spectralDensity μ (fun p => s p v)).map (act g) =
      spectralDensity μ (fun p => s p (row g v))

variable (a : SpectralOrbit G μ s)

def SpectralOrbit.moved (g : G) (p : P) (v : R) := s (a.act g p) (a.row g v)

theorem SpectralOrbit.meas (g : G) (v : R) :
    Measurable fun p => a.moved g p v :=
  (a.base (a.row g v)).comp (a.act g).measurable

theorem SpectralOrbit.pull (g : G) (v : R) :
    spectralDensity μ (fun p => s p v) =
      spectralDensity (μ.map (a.act g).symm) (fun p => a.moved g p v) := by
  have e := congrArg (Measure.map (a.act g).symm) (a.cov g v)
  rw [Measure.map_map (a.act g).symm.measurable (a.act g).measurable,
    (a.act g).symm_comp_self, Measure.map_id] at e
  refine e.trans ?_
  ext t ht
  unfold spectralDensity
  rw [Measure.map_apply (a.act g).symm.measurable ht,
    withDensity_apply _ ((a.act g).symm.measurable ht),withDensity_apply _ ht,
    setLIntegral_map ht (a.meas g v).ennreal_ofReal (a.act g).symm.measurable]
  simp only [SpectralOrbit.moved,MeasurableEquiv.apply_symm_apply]

variable [SigmaFinite μ] (η : Measure G) [SFinite η]

theorem SpectralOrbit.positive (v : R) :
    ∀ᵐ p ∂μ, ∀ᵐ g ∂η, 0 < s p v → 0 < a.moved g p v := by
  refine (Measure.ae_ae_comm ?_).mp (Eventually.of_forall fun g =>
    density_positive (a.base v) (a.meas g v) (a.pull g v))
  simp only [imp_iff_not_or]
  exact (measurableSet_lt measurable_const ((a.base v).comp measurable_snd)).compl.union
    (measurableSet_lt measurable_const (a.joint v))

theorem SpectralOrbit.cross (v w : R) :
    ∀ᵐ p ∂μ, ∀ᵐ g ∂η, s p v * a.moved g p w = s p w * a.moved g p v := by
  refine (Measure.ae_ae_comm ?_).mp (Eventually.of_forall fun g =>
    density_cross (a.base v) (a.base w) (a.meas g v) (a.meas g w)
      (fun p => a.nonneg p v) (fun p => a.nonneg p w)
      (fun p => a.nonneg _ _) (fun p => a.nonneg _ _) (a.pull g v) (a.pull g w))
  exact measurableSet_eq_fun (((a.base v).comp measurable_snd).mul (a.joint w))
    (((a.base w).comp measurable_snd).mul (a.joint v))

#print axioms XuGap.SpectralOrbit.meas
#print axioms XuGap.SpectralOrbit.pull
#print axioms XuGap.SpectralOrbit.positive
#print axioms XuGap.SpectralOrbit.cross

end XuGap
