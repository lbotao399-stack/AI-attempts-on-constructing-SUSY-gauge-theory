import D4Bridge.LiteralRestore

/-! Each physical direction can have its own constants and starting time. The displacement weight costs at most one at late times. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {ω : UnitSphere₃} {x y : Spatial}

variable {d r k m : ℕ} {a b : V} {t : ℝ}
attribute [local instance] sphere_compact angularHilbert_finite poleAngles_compact

theorem rate_cost (e : Bool) (ht : 0 ≤ t) : ‖SiteData.rate e t‖ ≤ 1 := by
  cases e
  · simp [SiteData.rate]
  simp only [SiteData.rate,if_true,radiusC,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)

theorem literal_energy (C : MultipletChart Z F) (O : WilsonTable (AngularHilbert d) V)
    (hω : ω.val 0 = 0) (e : Bool) (a b : V) {K δ : ℝ} (hp : 0 < δ)
    (h : ∀ᶠ t in atTop, ∃ D : H →L[ℂ] H, ‖D‖ ≤ K * Real.exp (-δ*t) ∧
      observedKernel C hω a b (O.value a b (sphereInput d ω) t) t m D) :
    orderedSignal C (cartesianModes d) O ω e a b ∈ energySignals Z := by
  refine ⟨m,K,δ,hp,(ordered_corners C _ O hω e a b m K δ).mpr ?_⟩
  filter_upwards [h,eventually_ge_atTop 0] with t ht ht₀
  obtain ⟨D,hd,hm⟩ := ht
  have hh := (observed_kernel_iff C hω _ _).mp hm
  have coh : CoherentSlice J physicalUnit (orderedCut C (cartesianModes d) O ω e a b t) :=
    (ordered_reading C (cartesianModes d) O hω e a b t).1
  refine (CoherentSlice.kernel_iff coh).mpr ⟨SiteData.rate e t • D,?_,?_⟩
  · exact (norm_smul_le (SiteData.rate e t) D).trans
      ((mul_le_of_le_one_left (norm_nonneg D) (rate_cost e ht₀)).trans hd)
  intro c hc
  rw [map_smul,Pi.smul_apply,hh c hc]
  rfl

def originalWeightedTest (C : MultipletChart Z F) (out : Fin k → V)
    (coeff : OriginalCoeffIndex d r k → ℝ → ℂ) (w : V →ₗ[ℂ] SlotSpace r)
    (a b : V) : Prop :=
  ∀ ω : UnitSphere₃, ∀ hω : ω.val 0 = 0, ∃ (m : ℕ) (K δ : ℝ), 0 < δ ∧
    ∀ᶠ t in atTop, ∃ D : H →L[ℂ] H, ‖D‖ ≤ K * Real.exp (-δ*t) ∧
      observedKernel C hω a b (originalPolynomial out coeff w a b ω t) t m D

theorem original_energy_test {out : Fin k → V}
    {coeff : OriginalCoeffIndex d r k → ℝ → ℂ} {w : V →ₗ[ℂ] SlotSpace r}
    (h : originalWeightedTest C out coeff w a b) (hω : ω.val 0 = 0) (e : Bool) :
    orderedSignal C (cartesianModes d) ((originalCoefficientTable out coeff).extend w)
      ω e a b ∈ energySignals Z := by
  obtain ⟨m,K,δ,hp,ht⟩ := h ω hω
  refine literal_energy C _ hω e a b (m := m) (K := K) hp ?_
  simp_rw [originalCoefficientTable_read]
  exact ht

#print axioms XuGap.NativeSchwartz.rate_cost
#print axioms XuGap.NativeSchwartz.literal_energy
#print axioms XuGap.NativeSchwartz.originalWeightedTest
#print axioms XuGap.NativeSchwartz.original_energy_test
end XuGap.NativeSchwartz
