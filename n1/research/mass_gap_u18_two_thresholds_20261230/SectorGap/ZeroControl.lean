import SectorGap.ZeroChart

/-!
# Costs on the physical disk from the finite zero list

The relative magnetic test is a cross multiplication. At a zero of
the ordinary partition it gives no information by itself. Continuity
and the identity theorem supply the missing inequality there.
-/

noncomputable section
open Metric Set Filter Recon.Moment
open scoped ComplexConjugate Topology
namespace SectorGap.ZeroGrid

variable {R : ℝ} {A P : ℂ → ℂ}

theorem cancel_dense (p : 0 < R) (d : DifferentiableOn ℂ A (ball 0 R))
    (nz : A 0 ≠ 0) (c : ContinuousOn P (ball 0 R)) {B : ℝ} (b : 0 ≤ B) :
    (∀ z ∈ ball (0:ℂ) R, ‖P z‖ ≤ B) ↔
    (∀ z ∈ ball (0:ℂ) R, ‖A z‖^2 * ‖P z‖^2 ≤ ‖A z‖^2 * B^2) := by
  constructor
  · exact fun h z hz => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2) (sq_nonneg _)
  intro h z hz
  by_contra! u
  have b₀ : A =ᶠ[𝓝 z] fun _ => 0 := by
    have t := (c.norm.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.eventually (lt_mem_nhds u)
    filter_upwards [isOpen_ball.mem_nhds hz,t] with w hw hw'
    by_contra ne
    have q := (mul_le_mul_iff_of_pos_left (pow_pos (norm_pos_iff.mpr ne) 2)).mp (h w hw)
    exact (not_lt_of_ge q) (pow_lt_pow_left₀ hw' b (by decide : 2 ≠ 0))
  exact nz ((d.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball (0:ℂ) R).isPreconnected hz b₀ (mem_ball_self p))

namespace Chart
variable (C : Chart R A)

def zeros (z : ℂ) := value C.a (coord R z)
def adjusted (P : ℂ → ℂ) (z : ℂ) := Complex.exp (-C.price.W z) * P z

theorem hits (p : 0 < R) {z : ℂ} (h : ‖coord R z‖ ≤ 2/3) :
    A z = 0 ↔ ∃ i, coord R z = C.a i := by
  have t : ‖coord R z‖ < 1 := by linarith
  have m : z ∈ ball (0:ℂ) (2*R) := by
    rw [coord_norm p,div_lt_iff₀ (by positivity),one_mul] at t
    exact mem_ball_zero_iff.mpr t
  rw [C.split _ m,mul_eq_zero,or_iff_left (C.nz _ h),value,Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i,_,hi⟩ => ⟨i,?_⟩,fun ⟨i,hi⟩ => ⟨i,Finset.mem_univ i,?_⟩⟩
  · have nd := den_ne ((C.inner i).trans_lt (by norm_num)) t
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hi).resolve_right nd)
  · simp [factor,hi]

theorem price_norm (P : ℂ → ℂ) (z : ℂ) :
    ‖C.adjusted P z‖ = ‖P z‖ / Real.exp (C.price.W z).re := by
  rw [adjusted,norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,div_eq_mul_inv,mul_comm]

theorem actual (p : 0 < R) {x : ℝ} (hx : (x:ℂ) ∈ ball (0:ℂ) R) :
    ‖C.adjusted A x‖ = ‖C.zeros x‖ := by
  rw [C.price_norm,C.price.on_real hx,C.split _ (ball_subset_ball (by linarith : R ≤ 2*R) hx),
    norm_mul,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (C.nz _ (coord_bound p hx)))]
  rfl

theorem modulus (p : 0 < R) (symm : ∀ z ∈ ball (0:ℂ) R, A (conj z) = conj (A z))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    ‖C.adjusted A z‖^2 = ‖C.zeros z‖ * ‖C.zeros (conj z)‖ := by
  have sub : ball (0:ℂ) R ⊆ ball 0 (2*R) := ball_subset_ball (by linarith)
  have hc := SymmetricLog.reflects hz
  rw [C.price_norm,div_pow,div_eq_iff (by positivity),C.price.eq z hz]
  have ne : ‖A z‖^2 = ‖A z‖ * ‖A (conj z)‖ := by rw [symm _ hz,Complex.norm_conj,pow_two]
  rw [ne,C.split _ (sub hz),C.split _ (sub hc),norm_mul,norm_mul]
  unfold zeros
  ring

theorem bounded (p : 0 < R) (symm : ∀ z ∈ ball (0:ℂ) R, A (conj z) = conj (A z))
    {z : ℂ} (hz : z ∈ ball (0:ℂ) R) : ‖C.adjusted A z‖ ≤ 1 := by
  have k (w : ℂ) (hw : w ∈ ball (0:ℂ) R) : ‖C.zeros w‖ ≤ 1 :=
    unit C.inner ((coord_bound p hw).trans_lt (by norm_num))
  apply le_of_sq_le_sq _ zero_le_one
  rw [C.modulus p symm hz,one_pow]
  exact mul_le_one₀ (k z hz) (norm_nonneg _) (k _ (SymmetricLog.reflects hz))

def Relative (P : ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ z ∈ ball (0:ℂ) R,
    ‖C.zeros z‖ * ‖C.zeros (conj z)‖ * ‖P z‖^2 ≤ ‖A z‖^2 * B^2

theorem relative_iff (p : 0 < R) (d : DifferentiableOn ℂ A (ball 0 R))
    (nz : A 0 ≠ 0) (symm : ∀ z ∈ ball (0:ℂ) R, A (conj z) = conj (A z))
    (c : ContinuousOn P (ball 0 R)) {B : ℝ} (b : 0 ≤ B) :
    C.Relative P B ↔ ∀ z ∈ ball (0:ℂ) R, ‖C.adjusted P z‖ ≤ B := by
  have ct : ContinuousOn (C.adjusted P) (ball 0 R) :=
    C.price.hol.continuousOn.neg.cexp.mul c
  rw [cancel_dense p d nz ct b]
  have eq (z : ℂ) (hz : z ∈ ball (0:ℂ) R) :
      ‖A z‖^2 * ‖C.adjusted P z‖^2 =
      ‖C.zeros z‖ * ‖C.zeros (conj z)‖ * ‖P z‖^2 := by
    rw [← C.modulus p symm hz]
    simp only [adjusted,norm_mul,mul_pow]
    ring
  exact ⟨fun h z hz => (eq z hz).trans_le (h z hz),
    fun h z hz => (eq z hz).symm.trans_le (h z hz)⟩

end Chart
end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.cancel_dense
#print axioms SectorGap.ZeroGrid.Chart.hits
#print axioms SectorGap.ZeroGrid.Chart.price_norm
#print axioms SectorGap.ZeroGrid.Chart.actual
#print axioms SectorGap.ZeroGrid.Chart.modulus
#print axioms SectorGap.ZeroGrid.Chart.bounded
#print axioms SectorGap.ZeroGrid.Chart.relative_iff
