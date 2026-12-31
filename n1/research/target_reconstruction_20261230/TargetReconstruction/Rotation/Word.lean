import TargetReconstruction.Rotation.WordLimit
import TargetReconstruction.Rotation.WordSlope
import TargetReconstruction.Rotation.Compare

/-! # Decay of projected words by radial comparison -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

variable {F : Space → ℂ} {χ : Fin 4 → ℝ} {R : ℝ} {i j : Fin 4}

private lemma radial (L : ∀ i, Law F χ R i) (h : ConeFunction F χ R)
    {B : ℝ} (hb : ∀ i, (L i).m.real Set.univ ≤ B)
    (i : Fin 4) (r : ℝ) (hr : 32*R ≤ r) (hr' : R+1 ≤ r) :
    -(6 * B * (32*R)^4 / r^6) ≤ χ i *
      (χ i * (L i).m2 r + 3/r * (χ i * (L i).m1 r) - 8/r^2 * (L i).mean r +
        2/r^2 * ∑ j, (L j).mean r) := by
  have rp : 0 < r := by linarith [h.pos]
  have hR := h.pos
  have sum := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j hj => (L i).lower (L j) (Finset.mem_erase.mp hj).1 h hr hr' (hb i) (hb j))
  have card : (Finset.univ.erase i).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, card, nsmul_eq_mul, Nat.cast_ofNat] at sum
  have e : ∑ j ∈ Finset.univ.erase i, (L j).mean r =
      (∑ j, (L j).mean r) - (L i).mean r :=
    eq_sub_of_add_eq (Finset.sum_erase_add _ (fun j => (L j).mean r) (Finset.mem_univ i))
  rw [e] at sum
  have tr := mul_le_mul_of_nonneg_left ((L i).trace_le hr') (by positivity : 0 ≤ r^2/2)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2/2)
  rw [show r^2/2 * -(6 * B * (32*R)^4 / r^6) = 3 * -(B / width R r / width R r) by
    unfold width
    field_simp
    ring]
  apply sum.trans
  rcases h.sign i with a|a <;> rw [a] <;> field_simp <;> linarith

private lemma rate (L : ∀ i, Law F χ R i) (h : ConeFunction F χ R) :
    ∃ C a : ℝ, 1 ≤ a ∧ R ≤ a ∧ ∀ i, ∀ r ≥ a,
      |(L i).mean r| ≤ C * (1 + Real.log (r/a)) / r^4 := by
  obtain ⟨k, _, hb⟩ := Finset.exists_max_image Finset.univ
    (fun i => (L i).m.real Set.univ) Finset.univ_nonempty
  let B := (L k).m.real Set.univ
  have bp : 0 ≤ B := measureReal_nonneg
  let a := 32*R + 2
  have ha : 1 ≤ a := by unfold a; linarith [h.pos]
  have ha' : R + 1 < a := by unfold a; linarith [h.pos]
  have hr : 32*R ≤ a := by unfold a; linarith
  suffices ∃ C, ∀ i, ∀ r ≥ a, |(L i).mean r| ≤ C * (1 + Real.log (r/a)) / r^4 by
    obtain ⟨C,hC⟩ := this
    exact ⟨C,a,ha,by linarith,hC⟩
  apply signRate (fun i => (L i).mean) (fun i r => χ i * (L i).m1 r)
    (fun i r => χ i * (L i).m2 r) χ a (6 * B * (32*R)^4)
    (by linarith) (by positivity) h.sign h.plus h.minus
  · intro i r hri
    exact ((L i).first (ha'.trans_le hri)).const_mul _
  · intro i r hri
    exact ((L i).second (ha'.trans_le hri)).const_mul _
  · intro i r _
    rw [Law.mean, ← mul_assoc, sign_sq h, one_mul]
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  · intro i r hri
    exact radial L h (fun j => hb j (Finset.mem_univ j)) i r (hr.trans hri) (ha'.le.trans hri)
  · intro i
    simpa only [mul_zero, Law.mean, Law.m0] using! (vanish h L i).const_mul (χ i)

end
end TargetReconstruction.Rotation.Word

namespace TargetReconstruction.Rotation
open Word

theorem wordRate : WordRate := by
  intro F χ R h
  let L := fun i => Classical.choice (laws h i)
  obtain ⟨C,a,ha,ha',hc⟩ := rate L h
  refine ⟨max C 0, a, by linarith, ?_⟩
  intro i r hr
  have hpos : 0 < a := by linarith
  have hrp := hpos.trans_le hr
  have h1 := hc i |r| hr
  rw [Law.mean, abs_mul, show |χ i| = 1 by rcases h.sign i with e|e <;> simp [e],
    one_mul, Law.m0, (L i).axisNorm _ (ha'.trans hr)] at h1
  have h2 : ‖F (r • axis i)‖ ≤ |‖F (|r| • axis i)‖ + ‖F ((-|r|) • axis i)‖| := by
    apply le_trans _ (le_abs_self _)
    rcases le_total 0 r with e|e
    · rw [abs_of_nonneg e]; exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [abs_of_nonpos e, neg_neg]; exact le_add_of_nonneg_left (norm_nonneg _)
  apply (h2.trans h1).trans
  rw [show |r|^4 = r^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
  have hlog := Real.log_nonneg ((one_le_div hpos).mpr hr)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul (le_max_left _ _) _ (by linarith) (le_max_right _ _)
  rw [Real.log_div hrp.ne' hpos.ne']
  linarith [Real.log_nonneg ha]

end TargetReconstruction.Rotation
