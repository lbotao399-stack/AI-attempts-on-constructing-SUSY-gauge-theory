import SelectedSector.Domination
import XuGap.FourGenerators

/-! The selected zero-energy operator need not be registered as a
decomposed operator. Norm identities for finite averages suffice. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

theorem ground_translate (S : JointSpectrum H) (v : H) (x : FourMomentum) :
    S.cut 0 (S.U x v) = S.cut 0 v := by
  have h := (S.U_cut x 0).symm.eq.trans (S.zero_energy x)
  exact congrArg (fun A : H →L[ℂ] H => A v) h

theorem orthogonal_defect (S : JointSpectrum H) (Ω w y : H)
    (hn : ‖Ω‖ = 1) (hΩ : S.cut 0 Ω = Ω) (hy : S.cut 0 y = S.cut 0 w) :
    ‖S.cut 0 w - ⟪Ω,w⟫_ℂ • Ω‖^2 ≤ ‖y‖^2 - ‖⟪Ω,w⟫_ℂ‖^2 := by
  have he : ⟪S.cut 0 w, Ω⟫_ℂ = conj ⟪Ω,w⟫_ℂ := by
    rw [(S.cut_band 0).hermitian,hΩ,inner_conj_symm]
  have hc := (S.cut_band 0).apply y
  rw [hy] at hc
  rw [norm_sub_sq (𝕜:=ℂ),inner_smul_right,he,norm_smul,hn,mul_one,
    mul_comm ⟪Ω,w⟫_ℂ (conj _), ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hc 2]

/-- The nonnegative residual is dominated by measurable finite norm
differences. The projection and the gap require no measurable choice. -/
theorem ground_on_word (S : ∀ l, JointSpectrum (K l)) (Ω w : ∀ l, K l)
    (a : ℝ) (hn : ∀ᵐ l ∂μ, ‖Ω l‖ = 1)
    (hΩ : ∀ᵐ l ∂μ, (S l).cut 0 (Ω l) = Ω l)
    (hV : Integrable (fun l => ‖⟪Ω l,w l⟫_ℂ‖^2) μ)
    (hE : (∫ l, ‖⟪Ω l,w l⟫_ℂ‖^2 ∂μ) = a)
    (y : ℕ → ∀ l, K l) (hy : ∀ n l, (S l).cut 0 (y n l) = (S l).cut 0 (w l))
    (hi : ∀ n, Integrable (fun l => ‖y n l‖^2) μ)
    (ht : Tendsto (fun n => ∫ l, ‖y n l‖^2 ∂μ) atTop (𝓝 a)) :
    ∀ᵐ l ∂μ, (S l).cut 0 (w l) = ⟪Ω l,w l⟫_ℂ • Ω l := by
  have hz := dominated_zero (μ:=μ)
    (fun l => ‖(S l).cut 0 (w l) - ⟪Ω l,w l⟫_ℂ • Ω l‖^2)
    (fun n l => ‖y n l‖^2 - ‖⟪Ω l,w l⟫_ℂ‖^2) (fun _ => sq_nonneg _)
    (fun n => (hi n).sub hV)
    (fun n => by
      filter_upwards [hn,hΩ] with l hl he
      exact orthogonal_defect (S l) (Ω l) (w l) (y n l) hl he (hy n l))
    (by
      simp_rw [fun n => integral_sub (hi n) hV,hE]
      simpa only [sub_self] using ht.sub_const a)
  filter_upwards [hz] with l h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

#print axioms XuGap.SelectedSector.ground_translate
#print axioms XuGap.SelectedSector.orthogonal_defect
#print axioms XuGap.SelectedSector.ground_on_word
end XuGap.SelectedSector
