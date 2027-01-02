import GoldAbsolute
import LocalWilson

/-! # Physical diagonal sum on the original fine gauge law -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {N : Side} {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry N b w)
    {j : ℕ} (x : Fin j → Lattice N) (d : ℝ)
include h

theorem sourceBeam_sublists (u : List (Lattice N × Bool)) (hu : u ∈ bilinearSublists x) :
    (∫ s, ‖sourceBeam b w (diagonalProduct u) s‖ ∂city _) =
      ‖∫ s, sourceBeam b w (diagonalProduct u) s ∂city _‖ := by
  have hn (s : Orbit N) : 0 ≤ sourceBeam b w (diagonalProduct u) s := by
    unfold sourceBeam seaDensity
    by_cases hz : wilsonWeight b w (readLinks s) = 0
    · simp [hz]
    exact mul_nonneg (Complex.zero_le_real.mpr (h.nonneg _))
      (diagonalProduct_nonneg _ _ (h.admissible _ hz).1 u (Finset.mem_filter.mp hu).2 _)
  have he : (∫ s, sourceBeam b w (diagonalProduct u) s ∂city _) =
      ((∫ s, ‖sourceBeam b w (diagonalProduct u) s‖ ∂city _ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun s => Complex.eq_coe_norm_of_nonneg (hn s))
  rw [he,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]

theorem sourceBeam_diagonal {O : GaugeField (N*2) → Grassmann N} (ho : Tame O)
    (A : ℝ) (hb : ∀ V : GaugeField (N*2), Regular (fermionLinks V) →
      ‖amplitude (opposite N) (fermionLinks V) (O V)‖ ≤ A *
        diagonalSum x d (fun P => amplitude (opposite N) (fermionLinks V) (P V))) :
    (∫ s, ‖sourceBeam b w O s‖ ∂city _) ≤
      A * diagonalSum x d (fun P => ∫ s, sourceBeam b w P s ∂city _) := by
  have hi (u : List (Lattice N × Bool)) :=
    (sourceBeam_read h (diagonalProduct_tame u)).1.norm.const_mul ((d^2/2)^u.length)
  have he :
      (∫ s, diagonalSum x d (fun P => sourceBeam b w P s) ∂city _) =
        diagonalSum x d (fun P => ∫ s, sourceBeam b w P s ∂city _) := by
    unfold diagonalSum
    rw [integral_finsetSum _ (fun u _ => hi u)]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [integral_const_mul,sourceBeam_sublists h x u hu]
  rw [← he,← integral_const_mul]
  refine integral_mono (sourceBeam_read h ho).1.norm
    ((integrable_finsetSum _ (fun u _ => hi u)).const_mul _) ?_
  intro s
  change ‖sourceBeam b w O s‖ ≤ A * diagonalSum x d (fun P => sourceBeam b w P s)
  have hmul :
      diagonalSum x d (fun P => sourceBeam b w P s) =
        ‖(wilsonWeight b w (readLinks s) : ℂ)‖ * diagonalSum x d
          (fun P => amplitude (opposite N) (fermionLinks (readLinks s)) (P (readLinks s))) := by
    rw [diagonalSum,diagonalSum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sourceBeam,seaDensity,norm_mul,mul_left_comm]
  rw [hmul,sourceBeam,seaDensity,norm_mul,mul_left_comm A]
  by_cases hz : wilsonWeight b w (readLinks s) = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_left (hb _ (h.admissible _ hz).1) (norm_nonneg _)

end
end Paper.Occupied
