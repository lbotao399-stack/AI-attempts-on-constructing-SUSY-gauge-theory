import SectorGap.ZeroGrid
import SectorGap.SymmetricLog

/-!
# A finite list of actual zeros on the doubled disk

The raw function may be large, without a uniform upper bound.
A finite bound on each compact disk is enough for the factorization.
The arbitrary scaling introduced to apply Schwarz is restored in H.
-/

noncomputable section
open Metric Set Recon.Moment
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid

def coord (R : ℝ) (z : ℂ) := z / ((2*R:ℝ):ℂ)

theorem coord_norm {R : ℝ} (p : 0 < R) (z : ℂ) :
    ‖coord R z‖ = ‖z‖ / (2 * R) := by
  rw [coord,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem coord_bound {R : ℝ} (p : 0 < R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    ‖coord R z‖ ≤ 2/3 := by
  rw [coord_norm p,div_le_iff₀ (by positivity)]
  linarith [mem_ball_zero_iff.mp hz]

theorem scaled {R : ℝ} (p : 0 < R) {z : ℂ} (hz : z ∈ ball (0:ℂ) (2*R)) :
    coord R z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,coord_norm p,div_lt_iff₀ (by positivity),one_mul]
  exact mem_ball_zero_iff.mp hz

theorem back {R : ℝ} (p : 0 < R) (z : ℂ) : ((2*R:ℝ):ℂ) * coord R z = z :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))

structure Chart (R : ℝ) (A : ℂ → ℂ) where
  n : ℕ
  a : Fin n → ℂ
  inner : ∀ i, ‖a i‖ ≤ 2/3
  H : ℂ → ℂ
  reg : DifferentiableOn ℂ H (ball 0 (2*R))
  split : ∀ z ∈ ball (0:ℂ) (2*R), A z = value a (coord R z) * H z
  nz : ∀ z, ‖coord R z‖ ≤ 2/3 → H z ≠ 0
  price : SymmetricLog.Price R H

variable {R : ℝ} {A : ℂ → ℂ}

theorem exists_chart (p : 0 < R) (d : DifferentiableOn ℂ A (ball 0 (2*R)))
    (c : ContinuousOn A (closedBall 0 (2*R))) (nz : A 0 ≠ 0) :
    Nonempty (Chart R A) := by
  obtain ⟨B,b⟩ := (isCompact_closedBall (0:ℂ) (2*R)).exists_bound_of_continuousOn c
  have pos : 0 < B := (norm_pos_iff.mpr nz).trans_le (b 0 (mem_closedBall_self (by positivity)))
  let w (t : ℂ) := ((2*R:ℝ):ℂ) * t
  have maps : MapsTo w (ball 0 1) (ball 0 (2*R)) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht ⊢
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_lt_mul_of_pos_left ht (by positivity : 0 < 2 * R)).trans_eq (mul_one _)
  let f (t : ℂ) := A (w t) / (B:ℂ)
  have s : Schur f := by
    refine ⟨(d.comp (by unfold w; fun_prop) maps).div_const _,fun t ht => ?_⟩
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le,div_le_iff₀ pos,one_mul]
    exact b _ (ball_subset_closedBall (maps ht))
  have ne := Complex.ofReal_ne_zero.mpr pos.ne'
  have p₀ : f 0 ≠ 0 := by simpa [f,w] using div_ne_zero nz ne
  obtain ⟨n,a,g,sg,ia,sep,ng,_,_⟩ := factorization f s p₀
  let H (z : ℂ) := (B:ℂ) * g (coord R z)
  have hH : DifferentiableOn ℂ H (ball 0 (2*R)) :=
    (sg.1.comp (by unfold coord; fun_prop) (fun _ hz => scaled p hz)).const_mul _
  have nH (z : ℂ) (hz : ‖coord R z‖ ≤ 2/3) : H z ≠ 0 :=
    mul_ne_zero ne (ng _ (mem_closedBall_zero_iff.mpr hz))
  have id (z : ℂ) (hz : z ∈ ball (0:ℂ) (2*R)) : A z = value a (coord R z) * H z := by
    have m := sep _ (scaled p hz)
    simp only [f,w,back p] at m
    rw [(div_eq_iff ne).mp m]
    simp only [value,H]
    ring
  obtain ⟨P⟩ := SymmetricLog.exists_price p (hH.mono (ball_subset_ball (by linarith : R ≤ 2*R)))
    (fun z hz => nH z (coord_bound p hz))
  exact ⟨⟨n,a,ia,H,hH,id,nH,P⟩⟩

end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.coord_norm
#print axioms SectorGap.ZeroGrid.coord_bound
#print axioms SectorGap.ZeroGrid.scaled
#print axioms SectorGap.ZeroGrid.back
#print axioms SectorGap.ZeroGrid.exists_chart
