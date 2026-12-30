import SelectedSector.SquareError
import SelectedSector.Coefficient

/-! Vacuum limits tested in the common space. A response may be
amplified before projection. There is no bound on the unprojected
row, on the amplification, or on the value in a selected sector. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {C : Common S F Λ}

theorem Common.response (C : Common S F Λ) (w : H) (b z : ℂ) :
    C.rn (b • w - z • (F.vacuum:H)) =ᵐ[C.ν] (fun l => b * C.rn w l - z) := by
  letI := C.probability
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _)
    (((C.integrable w).const_mul b).sub (integrable_const z))
  intro A hA _
  simp only [Pi.sub_apply]
  rw [C.read _ A hA,integral_sub ((C.integrable w).const_mul b).integrableOn
    (integrable_const z),integral_const_mul,C.read _ A hA,inner_sub_right,inner_smul_right,
    ← C.read (z • (F.vacuum:H)) A hA,integral_congr_ae (ae_restrict_of_ae (C.scalar z))]

theorem Common.response_limit {x : ℕ → H} {v : ℕ → Λ → ℂ}
    (h : ∀ n, C.rn (x n) =ᵐ[C.ν] v n) {b : ℕ → ℂ} {z : ℂ}
    (hs : Summable fun n => ‖b n • S.cut 0 (x n) - z • (F.vacuum:H)‖^2) :
    ∀ᵐ l ∂C.ν, Tendsto (fun n => b n * v n l) atTop (𝓝 z) := by
  let f (n : ℕ) (l : Λ) := b n * v n l - z
  have hm (n : ℕ) : C.rn (b n • x n - z • (F.vacuum:H)) =ᵐ[C.ν] f n := by
    filter_upwards [C.response (x n) (b n) z,h n] with l he hu
    rw [he]
    exact congrArg (fun c : ℂ => b n * c - z) hu
  have ht (n : ℕ) := C.mixed_norm _ _ (hm n)
  have hi (n : ℕ) : (∫ l, ‖f n l‖^2 ∂C.ν) =
      ‖b n • S.cut 0 (x n) - z • (F.vacuum:H)‖^2 := by
    rw [(ht n).2,map_sub,map_smul,map_smul,C.ground]
  have hx := square_errors (f:=f) (fun n => (ht n).1) (by simp_rw [hi]; exact hs)
  filter_upwards [hx] with l hl
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hl)

#print axioms XuGap.SelectedSector.Common.response
#print axioms XuGap.SelectedSector.Common.response_limit
end XuGap.SelectedSector
