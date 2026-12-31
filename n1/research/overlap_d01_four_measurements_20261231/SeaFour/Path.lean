import SeaFour.Draw

/-! Products of bounded paths on an ordered finite mass list. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {t A B C D : ℝ} {f g : ℝ → ℂ}
structure PathBound (t A C : ℝ) (f : ℝ → ℂ) : Prop where
  nn : 0 ≤ A
  cost : 0 ≤ C
  size : ∀ m ∈ Set.Icc 0 t, ‖f m‖ ≤ A
  walk : ∀ (n : ℕ) (q : ℕ → ℝ), Monotone q → 0 ≤ q 0 → q n ≤ t →
    SeaChiral.length f n q ≤ C * A

theorem sum_path (a : PathBound t A C f) (b : PathBound t B D g)
    {M : ℝ} (c : C ≤ M) (d : D ≤ M) :
    PathBound t (A+B) M (fun x => f x + g x) := by
  refine ⟨add_nonneg a.nn b.nn,a.cost.trans c,fun m h =>
    (norm_add_le _ _).trans (add_le_add (a.size m h) (b.size m h)),?_⟩
  intro n q h u v
  apply le_trans _ (show C*A + D*B ≤ M*(A+B) by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right c a.nn)
      (mul_le_mul_of_nonneg_right d b.nn))
  apply le_trans _ (add_le_add (a.walk n q h u v) (b.walk n q h u v))
  unfold SeaChiral.length
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [add_sub_add_comm]
    exact norm_add_le _ _

theorem prod_path (a : PathBound t A C f) (b : PathBound t B D g) :
    PathBound t (A*B) (C+D) (fun x => f x * g x) := by
  refine ⟨mul_nonneg a.nn b.nn,add_nonneg a.cost b.cost,fun m h => ?_,?_⟩
  · rw [norm_mul]
    exact mul_le_mul (a.size m h) (b.size m h) (norm_nonneg _) a.nn
  intro n q h u v
  apply le_trans _ (show C*A*B+A*(D*B) ≤ (C+D)*(A*B) from le_of_eq (by ring))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (a.walk n q h u v) b.nn)
    (mul_le_mul_of_nonneg_left (b.walk n q h u v) a.nn))
  unfold SeaChiral.length
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h₁ := a.size (q i) ⟨u.trans (h (Nat.zero_le _)),(h (Finset.mem_range.mp hi).le).trans v⟩
  have h₂ := b.size (q (i+1)) ⟨u.trans (h (Nat.zero_le _)),(h (Finset.mem_range.mp hi)).trans v⟩
  rw [show f (q (i+1))*g (q (i+1))-f (q i)*g (q i) =
    (f (q (i+1))-f (q i))*g (q (i+1))+f (q i)*(g (q (i+1))-g (q i)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

#print axioms XuGap.SeaFour.PathBound
#print axioms XuGap.SeaFour.sum_path
#print axioms XuGap.SeaFour.prod_path

end XuGap.SeaFour
