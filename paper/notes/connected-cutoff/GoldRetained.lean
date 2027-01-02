import GoldDiagonal

/-! # A bound for every retained column using physical diagonal readings -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ)
variable (i d : ℕ)

private theorem retained_div_bound {Y z r M B Z A : ℝ}
    (hz : 0 < z) (hZ : 0 < Z) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hy : Y ≤ r*M) (hm : M ≤ A*B) (hv : Z ≤ r*z) :
    Y/z ≤ r^2 * A * (B/Z) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hz hZ]
  refine (mul_le_mul_of_nonneg_right (hy.trans
    (mul_le_mul_of_nonneg_left hm hr)) hZ.le).trans ?_
  exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ r*(A*B))).trans_eq (by ring)

variable {b : ℝ} {w : SU2 → ℝ} (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    {D : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D)
    {j : ℕ} (x : Fin j → Lattice (cell m B R.L (i+(d+1)))) (a : ℝ)
include h hD

theorem retainedBeam_diagonal
    {O : GaugeField (cell m B R.L (i+(d+1))*2) → Grassmann (cell m B R.L (i+(d+1)))}
    (ho : Tame O) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ V, Regular (fermionLinks V) →
      ‖amplitude (opposite _) (fermionLinks V) (O V)‖ ≤ A *
        diagonalSum x a (fun P => amplitude (opposite _) (fermionLinks V) (P V)))
    (s : Orbit (cell m B R.L i)) :
    let r := Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))
    ‖retainedBeam G m B β i (d+1) b w O s /
      retainedBeam G m B β i (d+1) b w (fun _ => 1) s‖ ≤
      r^2 * A * diagonalSum x a (expectation b w) := by
  intro r
  let N := cell m B R.L (i+(d+1))
  let F := fun P : GaugeField (N*2) → Grassmann N => ∫ t, sourceBeam b w P t ∂city _
  have he (P : GaugeField (N*2) → Grassmann N) (hp : Tame P) :
      F P / F (fun _ => 1) = expectation b w P := by
    have e := (retainedBeam_expectation G m B β i (d+1) h hp).2
    unfold retainedBeam at e
    rw [(goldPush_balance G m B β i (d+1) 0 (sourceBeam_read h hp).1).2,
        (goldPush_balance G m B β i (d+1) 0 (sourceBeam_read h (tame_const 1)).1).2] at e
    exact e
  have hw : diagonalSum x a (expectation b w) = diagonalSum x a F / ‖F (fun _ => 1)‖ := by
    rw [diagonalSum,diagonalSum,Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← he _ (diagonalProduct_tame u),norm_div,mul_div_assoc]
  have hv := (goldPush_range G m B β i hD d 0
    (sourceBeam_read h (tame_const 1)).1 (sourceBeam_vacuum_nonneg h) s).2
  have hn : F (fun _ => 1) ≠ 0 := by
    unfold F
    rw [(sourceBeam_read h (tame_const 1)).2]
    exact (h.finite (tame_const 1)).2
  rw [hw,norm_div]
  exact retained_div_bound (norm_pos_iff.mpr (retainedBeam_nonzero G m B β i d h s))
    (norm_pos_iff.mpr hn) (Real.exp_pos _).le hA (diagonalSum_nonneg x a F)
    (goldPush_absolute G m B β i d hD 0 (sourceBeam_read h ho).1 s)
    (sourceBeam_diagonal h x a ho A hb) hv

end
end Paper.Occupied
