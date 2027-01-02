import SelectedSector.Read
import SelectedSector.Projection

/-! Only scalar autocorrelations at differences of grid points are used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]

theorem autocorrelation (S : JointSpectrum H) (x y : FourMomentum) (u : H) :
    ⟪S.U x u,S.U y u⟫_ℂ = ⟪u,S.U (-x + y) u⟫_ℂ := by
  rw [S.U_adjoint,S.U_add,ContinuousLinearMap.mul_apply]

variable {I : Type} [Fintype I]

theorem mean_norm (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))
    (u : H) (v : ∀ l, K l) (x : I → FourMomentum) (c : ℝ)
    (hr : ∀ i j, Read μ u v (S.U (-x i + x j) u)
      (fun l => (T l).U (-x i + x j) (v l))) :
    Integrable (fun l => ‖c • ∑ i, (T l).U (x i) (v l)‖^2) μ ∧
      (∫ l, ‖c • ∑ i, (T l).U (x i) (v l)‖^2 ∂μ) = ‖c • ∑ i, S.U (x i) u‖^2 := by
  have hp (i j : I) : Read μ (S.U (x i) u) (fun l => (T l).U (x i) (v l))
      (S.U (x j) u) (fun l => (T l).U (x j) (v l)) := by
    simp only [Read,autocorrelation]
    exact hr i j
  have h := Read.sum_sq (b:=fun i => S.U (x i) u)
    (B:=fun l i => (T l).U (x i) (v l)) hp Finset.univ (fun _ => (c:ℂ))
  simpa only [Complex.coe_smul,←Finset.smul_sum] using h

theorem mean_cut (S : JointSpectrum H) (x : I → FourMomentum) (c : ℝ)
    (hc : c * Fintype.card I = 1) (u : H) :
    S.cut 0 (c • ∑ i, S.U (x i) u) = S.cut 0 u := by
  rw [← Complex.coe_smul, map_smul, map_sum]
  simp_rw [ground_translate]
  rw [Finset.sum_const,Finset.card_univ,Complex.coe_smul,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,hc,one_smul]

theorem ground_from_translations (S : JointSpectrum H) (T : ∀ l, JointSpectrum (K l))
    (u : H) (v Ω : ∀ l, K l) (hn : ∀ᵐ l ∂μ, ‖Ω l‖ = 1)
    (hΩ : ∀ᵐ l ∂μ, (T l).cut 0 (Ω l) = Ω l)
    (hV : Integrable (fun l => ‖⟪Ω l,v l⟫_ℂ‖^2) μ)
    (hE : (∫ l, ‖⟪Ω l,v l⟫_ℂ‖^2 ∂μ) = ‖S.cut 0 u‖^2)
    (J : ℕ → Type) [∀ n, Fintype (J n)] (x : ∀ n, J n → FourMomentum) (c : ℕ → ℝ)
    (hc : ∀ n, c n * Fintype.card (J n) = 1)
    (hr : ∀ n i j, Read μ u v (S.U (-x n i + x n j) u)
      (fun l => (T l).U (-x n i + x n j) (v l)))
    (ht : Tendsto (fun n => c n • ∑ i, S.U (x n i) u) atTop (𝓝 (S.cut 0 u))) :
    ∀ᵐ l ∂μ, (T l).cut 0 (v l) = ⟪Ω l,v l⟫_ℂ • Ω l := by
  have h (n : ℕ) := mean_norm S T u v (x n) (c n) (hr n)
  refine ground_on_word T Ω v _ hn hΩ hV hE
    (fun n l => c n • ∑ i, (T l).U (x n i) (v l))
    (fun n l => mean_cut (T l) (x n) (c n) (hc n) (v l)) (fun n => (h n).1) ?_
  simp_rw [fun n => (h n).2]
  exact ht.norm.pow 2

#print axioms XuGap.SelectedSector.autocorrelation
#print axioms XuGap.SelectedSector.mean_norm
#print axioms XuGap.SelectedSector.mean_cut
#print axioms XuGap.SelectedSector.ground_from_translations
end XuGap.SelectedSector
