import GoldNorm
import GoldMoving

/-! Relative vacuum replacement for nonnegative diagonal products, without
any bound on their size. A mixed column uses its physical diagonal sum. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)
    {D : ℝ} {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    {j : ℕ} (x : Fin j → Lattice (cell m B R.L (i+(d+1))))
    {H F : C(GaugeField (cell m B R.L i*2),ℂ)}
include h

theorem retainedBeam_diagonal_replacement
    (u : List (Lattice (cell m B R.L (i+(d+1))) × Bool)) (hu : u ∈ bilinearSublists x)
    (hf : JointReading D (retainedBeam G m B β i (d+1) b w (fun _ => 1))
      (retainedBeam G m B β i (d+1) b w (diagonalProduct u))
      (expectation b w (diagonalProduct u)) H F)
    (H' : C(GaugeField (cell m B R.L i*2),ℂ)) :
    ‖expectation b w (diagonalProduct u) - ∫ s, H' (readLinks s) * F (readLinks s) ∂city _‖ ≤
      (‖H-H'‖ * Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
        ‖expectation b w (diagonalProduct u)‖ := by
  have ho := diagonalProduct_tame u
  have he := retainedBeam_replacement G m B β i d h ho hf H'
  rw [sourceBeam_sublists h x u hu,← norm_div,(sourceBeam_quotient h ho).2] at he
  exact he

theorem retainedBeam_column_replacement
    (hx : Function.Injective x) (l : Fin j → Field) (Z : Matrix Field Field ℂ)
    {r : ℝ} (hr : 0 < r)
    (hf : JointReading D (retainedBeam G m B β i (d+1) b w (fun _ => 1))
      (retainedBeam G m B β i (d+1) b w (column x l Z)) (expectation b w (column x l Z)) H F)
    (H' : C(GaugeField (cell m B R.L i*2),ℂ)) :
    ‖expectation b w (column x l Z) - ∫ s, H' (readLinks s) * F (readLinks s) ∂city _‖ ≤
      (‖H-H'‖ * Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
        (((∏ t, ∑ p, ‖Z (l t) p‖ * pairedFactor r p) * Real.sqrt j.factorial) *
          diagonalSum x r (expectation b w)) := by
  have ho := column_tame x l Z
  refine (retainedBeam_replacement G m B β i d h ho hf H').trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [div_le_iff₀ (norm_pos_iff.mpr (sourceBeam_quotient h ho).1)]
  refine sourceBeam_diagonal_norm h x r ho ?_ le_rfl
  intro V hV
  rw [mul_assoc]
  exact local_column_bound _ _ hV V hr _ hx _ _ (diagonalSum_nonneg x r _)
    (diagonalSum_bound x r _ _ V)

omit h in
theorem retained_relative_limit {a : Side} {D : ℝ} {z z' y y' : ℕ → Orbit a → ℂ}
    {e e' : ℕ → ℂ} {H H' F F' : ℕ → C(GaugeField (a*2),ℂ)}
    (hv : ∀ᶠ n in atTop, JointReading D (z n) (y n) (e n) (H n) (F n))
    (hv' : ∀ᶠ n in atTop, JointReading D (z' n) (y' n) (e' n) (H' n) (F' n))
    (hp : ∀ t : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) * t (readLinks s) ∂city _)
        atTop (𝓝 0))
    (R : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n ∧
      ‖e n - ∫ s, H' n (readLinks s) * F n (readLinks s) ∂city _‖ ≤
        (‖H n-H' n‖ * Real.exp (2 * D * Fintype.card (Edge (Site (More a))))) * R n) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ‖e n - ∫ s, beamProbability (z' n) s * (y n s / z n s) ∂city _‖ ≤ ε * R n := by
  intro ε hε
  have hc := (joint_vacuum_converges hv hv' hp).norm.mul_const
    (Real.exp (2 * D * Fintype.card (Edge (Site (More a)))))
  rw [norm_zero,zero_mul] at hc
  filter_upwards [hv,hv',hr,hc.eventually (gt_mem_nhds hε)] with n hn hn' hm hs
  simp_rw [← hn'.normalized,← hn.test]
  exact hm.2.trans (mul_le_mul_of_nonneg_right (le_of_lt hs) hm.1)

end
end Paper.Occupied
