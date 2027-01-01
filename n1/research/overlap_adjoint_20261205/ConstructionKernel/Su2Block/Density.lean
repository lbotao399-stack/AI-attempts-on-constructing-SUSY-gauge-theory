import Su2Block.Original

/-! A density is specified by all its ordered moments on each link configuration. Dependence on the exterior test is linear, with the signs determined before integration. -/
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

structure Density (n : ℕ) where
  read : Config n → Ket (Slot n)
  bounded : ∀ p, Bounded n (fun U => read U p)

theorem constant_test (r : FixedRegulator) (μ : ℝ) (p : Bra r.slots) :
    finiteTest r μ (fun _ => p) := by
  apply blade_span p (fun q => finiteTest r μ (fun _ => q))
  · intro k f
    have h := Presentation.word (r:=r) (μ:=μ) (fun _ => 1) (fun _ => f)
      1 (fun i => len (f i)) measurable_const measurable_const zero_le_one
      (fun _ => len_nonneg _) (fun _ _ => (norm_one (α:=ℂ)).le) (fun _ _ _ => le_rfl)
    have he : insertion r (fun _ => 1) (fun _ => f) = fun _ => blade f := by
      funext U
      exact one_smul ℂ _
    rw [he] at h
    exact ⟨_,h⟩
  · intro z _ h
    exact h.smul z
  intro _ _ h g
  exact h.add g

def microscopic (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial r)
    {μ : ℝ} (h : finiteTest r μ P) : Density r.geometry.n where
  read U := (gaugeDensity r.beta U:ℂ) •
    ((fieldKet U m).comp (LinearMap.mulRight ℂ (P U)))
  bounded p := bounded_test m ((constant_test r μ p).mul h)

theorem microscopic_read (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial r)
    {μ : ℝ} (h : finiteTest r μ P) (U : r.gaugeConfig) (p : Bra r.slots) :
    (microscopic r m P h).read U p =
      (gaugeDensity r.beta U : ℂ) * fieldKet U m (p * P U) := rfl

theorem microscopic_empty (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial r)
    {μ : ℝ} (h : finiteTest r μ P) (U : r.gaugeConfig) :
    (microscopic r m P h).read U 1 = testDensity r m P U := by
  rw [microscopic_read,one_mul,testDensity]

def mark (D : Density n) {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    Density n where
  read U := (D.read U).comp (LinearMap.mulRight ℂ (P U))
  bounded p := ((Observable.const p).product h).read D.read D.bounded

def total (D : Density n) : ℂ :=
  ∫ U, D.read U 1 ∂linkMeasure n

theorem total_source (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial r)
    {μ : ℝ} (h : finiteTest r μ P) :
    total (microscopic r m P h) / denominator (n:=r.geometry.n) r.beta m =
      testIntegral r m P Set.univ := by
  simp only [total,microscopic_empty,testIntegral,Measure.restrict_univ,integral_div]

end XuGap.Su2Construction.Block
end
