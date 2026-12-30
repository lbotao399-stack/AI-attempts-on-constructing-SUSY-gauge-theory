import SeaRows.Sea

/-! The height sum uses the distinct original singular values. A repeated
eigenvalue contributes one projection, and the original kernel is retained. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

def spectrumRows (U : Config n) : Finset ℝ :=
  Finset.univ.image (fun i => Real.sqrt (energyEigen U i))

theorem height_nonneg {U : Config n} {c : ℝ} (hc : c ∈ spectrumRows U) : 0 ≤ c := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  exact Real.sqrt_nonneg _

theorem height_self (U : Config n) (c : ℝ) :
    star (heightProjection U c) = heightProjection U c :=
  energyMask_selfadjoint U _

theorem height_idem (U : Config n) (c : ℝ) :
    heightProjection U c * heightProjection U c = heightProjection U c :=
  energyMask_idempotent U _

theorem spectral_partition (U : Config n) :
    ∑ c ∈ spectrumRows U, heightProjection U c = 1 := by
  let V := energyFrame U
  let d : ℝ → Slot n → ℝ := fun c i => if decide (energyEigen U i = c^2) then 1 else 0
  change ∑ c ∈ spectrumRows U, specLinear V (d c) = 1
  rw [← map_sum]
  have f : ∑ c ∈ spectrumRows U, d c = (1 : Slot n → ℝ) := by
    funext i
    rw [Finset.sum_apply]
    let r := Real.sqrt (energyEigen U i)
    have hr : r ∈ spectrumRows U := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [Finset.sum_eq_single_of_mem r hr]
    · simp [d,r,Real.sq_sqrt (energy_eigen_nonnegative U i)]
    · intro c hc hn
      have he : energyEigen U i ≠ c^2 := by
        intro hh
        exact hn (by rw [show r = Real.sqrt (energyEigen U i) from rfl,hh,
          Real.sqrt_sq (height_nonneg hc)])
      simp [d,he]
  rw [f]
  exact spec_one _ (energyFrame_unitary_right U)

theorem separate_heights {U : Config n} {c d : ℝ}
    (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U) (hne : c ≠ d) :
    heightProjection U c * heightProjection U d = 0 := by
  have he : c^2 ≠ d^2 := by
    intro h
    exact hne (by simpa only [Real.sqrt_sq (height_nonneg hc),
      Real.sqrt_sq (height_nonneg hd)] using congrArg Real.sqrt h)
  unfold heightProjection energyMask
  rw [spec_mul _ (energyFrame_unitary_left U)]
  change specLinear (energyFrame U) _ = 0
  convert map_zero (specLinear (energyFrame U)) using 1
  congr 1
  funext i
  by_cases hh : energyEigen U i = c^2 <;> simp [hh,he]

#print axioms XuGap.SeaRows.spectrumRows
#print axioms XuGap.SeaRows.height_nonneg
#print axioms XuGap.SeaRows.height_self
#print axioms XuGap.SeaRows.height_idem
#print axioms XuGap.SeaRows.spectral_partition
#print axioms XuGap.SeaRows.separate_heights

end XuGap.SeaRows
