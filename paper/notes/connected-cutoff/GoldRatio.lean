import GoldModulus

/-! # Lipschitz control of the normalized marked density

Divide the numerator error by the larger vacuum value first. This
uses the one-sided relative bound and leaves only two factors of the
last kernel oscillation, the same cost as for the uniform bound.
-/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

private theorem normalized_mark {x z : ℂ} {A R M I Z : ℝ}
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hm : 0 ≤ M) (hz : z ≠ 0)
    (hx : ‖x‖ ≤ A * R * I) (hi : I ≤ M * Z) (hv : Z ≤ R * ‖z‖) :
    ‖x/z‖ ≤ A * (R^2 * M) := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hz)]
  exact (hx.trans (mul_le_mul_of_nonneg_left
    (hi.trans (mul_le_mul_of_nonneg_left hv hm)) (mul_nonneg ha hr))).trans_eq (by ring)

private theorem normalized_diff {x y z w : ℂ} {δ L : ℝ}
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hn : z ≠ 0) (hn' : w ≠ 0)
    (hs : ‖w‖ ≤ ‖z‖) (hδ : ‖z‖ - ‖w‖ ≤ δ * ‖z‖)
    (hx : ‖(x-y)/z‖ ≤ δ * L) (hy : ‖y/w‖ ≤ L) :
    ‖x/z - y/w‖ ≤ 2 * δ * L := by
  have h : ‖(w-z)/z‖ ≤ δ := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn),norm_sub_rev]
    have he : ‖z-w‖ = ‖z‖ - ‖w‖ := by
      calc
        _ = ‖((‖z‖ : ℝ) : ℂ) - ((‖w‖ : ℝ) : ℂ)‖ :=
          congrArg norm (congrArg₂ (· - ·) (Complex.eq_coe_norm_of_nonneg hz)
            (Complex.eq_coe_norm_of_nonneg hw))
        _ = _ := by rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hs)]
    exact he.le.trans hδ
  have he : x/z - y/w = (x-y)/z + (w-z)/z * (y/w) := by field_simp; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add hx (mul_le_mul h hy (norm_nonneg _) ((norm_nonneg _).trans h))).trans_eq (by ring)

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group} {W : Hom.Postal}
    (G : Gold K R L W) (m B : Side) (β : ℕ → ℝ) (i d : ℕ)

theorem goldPush_nonneg (lag : ℕ) {z : Orbit (cell m B R.L (i+d)) → ℂ}
    (hn : ∀ u, 0 ≤ z u) (s : Orbit (cell m B R.L i)) :
    0 ≤ goldPush G m B β i d lag z s := by
  induction d generalizing lag with
  | zero => exact hn _
  | succ d ih => exact ih (lag+1) (pushContraction_nonneg _ _ _ (ae_of_all _ hn))

theorem goldPush_ratio {D M : ℝ} (hD : |β (i+1)*K.bind.penalty| ≤ D) (hM : 0 ≤ M)
    (lag : ℕ) {f z : Orbit (cell m B R.L (i+(d+1))) → ℂ}
    (hf : Integrable f (city _)) (hz : Integrable z (city _)) (hn : ∀ u, 0 ≤ z u)
    (hne : (∫ u, z u ∂city _) ≠ 0)
    (hI : (∫ u, ‖f u‖ ∂city _) ≤ M * ‖∫ u, z u ∂city _‖) :
    let A := 2 * D * Fintype.card (Edge (Site (More (cell m B R.L i))))
    let g := fun s => goldPush G m B β i (d+1) lag f s / goldPush G m B β i (d+1) lag z s
    (∀ s, ‖g s‖ ≤ Real.exp A ^ 2 * M) ∧
      ∀ s t, ‖g s - g t‖ ≤ 2 * A * (Real.exp A ^ 2 * M) * dist (readLinks s) (readLinks t) := by
  intro A g
  let F := goldPush G m B β i (d+1) lag f
  let Z := goldPush G m B β i (d+1) lag z
  have hd := (abs_nonneg _).trans hD
  have ha : 0 ≤ A := by unfold A; positivity
  have hv (s) : ‖∫ u, z u ∂city _‖ ≤ Real.exp A * ‖Z s‖ :=
    (goldPush_range G m B β i hD d lag hz hn s).2
  have hp (s) : 0 ≤ Z s := goldPush_nonneg G m B β i (d+1) lag hn s
  have hn' (s) : Z s ≠ 0 := by
    have h := hv s
    intro he
    rw [he,norm_zero,mul_zero] at h
    exact (not_lt.mpr h) (norm_pos_iff.mpr hne)
  have hg (s) : ‖g s‖ ≤ Real.exp A ^ 2 * M := by
    have h := normalized_mark (x:=F s) (A:=1) zero_le_one (Real.exp_pos A).le hM
      (hn' s) (by rw [one_mul]; exact goldPush_absolute G m B β i d hD lag hf s) hI (hv s)
    rw [one_mul] at h
    exact h
  have hl (s t) (hst : ‖Z t‖ ≤ ‖Z s‖) :
      ‖g s - g t‖ ≤ 2 * A * (Real.exp A ^ 2 * M) * dist (readLinks s) (readLinks t) := by
    have he := normalized_mark (x:=F s - F t) (mul_nonneg ha dist_nonneg)
      (Real.exp_pos A).le hM (hn' s) (goldPush_lipschitz G m B β i d hD lag hf s t) hI (hv s)
    exact (normalized_diff (hp s) (hp t) (hn' s) (hn' t) hst
      (goldPush_relative G m B β i d hD lag hz hn s t) he (hg t)).trans_eq (by ring)
  refine ⟨hg,fun s t => ?_⟩
  rcases le_total (‖Z t‖) (‖Z s‖) with h|h
  · exact hl s t h
  · rw [norm_sub_rev,dist_comm]
    exact hl t s h

end
end Paper.Occupied
