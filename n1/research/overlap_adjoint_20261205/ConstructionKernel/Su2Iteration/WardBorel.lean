import Su2Iteration.Regular

/-! All terms have individual bounded Borel readings on the physical support. Equating the integral of an undefined summand to zero is never used. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial r)

def indexReading (U : r.gaugeConfig) : ℂ :=
  (indexValue r U:ℂ) * testDensity r m P U

def massReading := testDensity r m (fun U => insertionMass U m * P U)

def jacobianReading (c : ℂ) (U : r.gaugeConfig) : ℂ :=
  testDensity r m P U * Complex.exp (c * (indexValue r U:ℂ))

def changeReading (c : ℂ) (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U:ℂ) *
    originalForm r.geometry.n ((rotation U c)ᵀ * majoranaMatrix U m * rotation U c)
      (ExteriorAlgebra.map (rotation U c).vecMulLinear (P U))

theorem change_equality (c : ℂ) : changeReading r m P c = jacobianReading r m P c := by
  funext U
  rw [changeReading,jacobianReading,testDensity]
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [hu]
  rw [microscopic_change r U m _ hu,mul_assoc]

theorem ward_equality (U : r.gaugeConfig) :
    testDensity r m (fun V => variation (axialQ V) (P V)) U + massReading r m P U =
      indexReading r m P U := by
  simp only [indexReading,massReading,testDensity]
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [hu]
  rw [← mul_add,← map_add,microscopic_ward r U m _ hu,mul_left_comm]

variable {r P}

theorem Regular.index (h : Regular r P) : Bounded r.geometry.n (indexReading r m P) := by
  have he : indexReading r m P = fun U => (extendedAxial U).trace * testDensity r m P U := by
    funext U
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [indexReading,testDensity,hu]
    rw [indexReading,extended_index r U (physical_admitted hu)]
  rw [he]
  exact (bounded_continuous continuous_extendedAxial.matrix_trace).mul (h.read m)

theorem Regular.mass (h : Regular r P) : Bounded r.geometry.n (massReading r m P) := by
  have he : massReading r m P = fun U => indexReading r m P U -
      testDensity r m (fun V => variation (axialQ V) (P V)) U :=
    funext fun U => eq_sub_of_add_eq' (ward_equality r m P U)
  rw [he]
  exact (h.index m).minus (h.vary.read m)

theorem Regular.jacobian (h : Regular r P) (c : ℂ) :
    Bounded r.geometry.n (jacobianReading r m P c) := by
  have he : jacobianReading r m P c =
      fun U => testDensity r m P U * Complex.exp (c * (extendedAxial U).trace) := by
    funext U
    by_cases hu : gaugeDensity r.beta U = 0
    · simp [jacobianReading,testDensity,hu]
    rw [jacobianReading,extended_index r U (physical_admitted hu)]
  rw [he]
  exact (h.read m).mul (bounded_continuous
    (continuous_const.mul continuous_extendedAxial.matrix_trace).cexp)

end XuGap.Su2Construction.Block
end
