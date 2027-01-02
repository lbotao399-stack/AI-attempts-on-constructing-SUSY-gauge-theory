import GoldJoint

/-! L¹ contraction through the complete native block chain, and
quantitative replacement of a normalized vacuum. -/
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

theorem goldPush_norm_integral (lag : ℕ)
    {f : Orbit (cell m B R.L (i+d)) → ℂ} (hf : Integrable f (city _)) :
    (∫ s, ‖goldPush G m B β i d lag f s‖ ∂city _) ≤ ∫ u, ‖f u‖ ∂city _ := by
  let z := fun u => ((2 * ‖f u‖ : ℝ) : ℂ)
  have hi : Integrable z (city _) := (hf.norm.const_mul 2).ofReal
  have hn : ∀ u, 0 ≤ z u := fun u => Complex.zero_le_real.mpr (by positivity)
  have hc : ∀ u, ChiralBound (z u) (f u) (z u) := by
    intro u
    refine ⟨hn u,hn u,?_⟩
    unfold z
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  obtain ⟨hz,he⟩ := goldPush_balance G m B β i d lag hi
  have hu := integral_mono (((goldPush_balance G m B β i d lag hf).1.norm).const_mul (2:ℝ))
    hz.norm (fun s => by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,sq (‖goldPush G m B β i d lag z s‖)]
      norm_num
      exact (goldPush_chiral G m B β i d lag hi hf hi hc s).2.2)
  have hE : ‖∫ u, z u ∂city _‖ = 2 * ∫ u, ‖f u‖ ∂city _ := by
    unfold z
    rw [integral_complex_ofReal,integral_const_mul,Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => norm_nonneg _))]
  rw [integral_const_mul,← gold_positive_integral (goldPush_nonneg G m B β i d lag hn),he,hE] at hu
  exact le_of_mul_le_mul_left hu (by norm_num : (0:ℝ) < 2)

private theorem retained_integrable {a : Side} (g : C(GaugeField (a*2),ℂ)) :
    Integrable (fun s => g (readLinks s)) (city _) :=
  Integrable.of_bound (g.measurable.comp (read_links_preserve a).measurable).aestronglyMeasurable
    ‖g‖ (ae_of_all _ fun _ => g.norm_coe_le_norm _)

namespace JointReading

theorem replacement {a : Side} {D : ℝ} {z y : Orbit a → ℂ}
    {e : ℂ} {H F : C(GaugeField (a*2),ℂ)} (h : JointReading D z y e H F)
    (H' : C(GaugeField (a*2),ℂ)) :
    ‖e - ∫ s, H' (readLinks s) * F (readLinks s) ∂city _‖ ≤
      (‖H-H'‖ * Real.exp (2 * D * Fintype.card (Edge (Site (More a))))) *
      ∫ s, ‖H (readLinks s) * F (readLinks s)‖ ∂city _ := by
  let A := 2 * D * Fintype.card (Edge (Site (More a)))
  have hi : Integrable (fun s => H (readLinks s) * F (readLinks s)) (city _) :=
    retained_integrable (H*F)
  have hi' : Integrable (fun s => H' (readLinks s) * F (readLinks s)) (city _) :=
    retained_integrable (H'*F)
  rw [← h.value,← integral_sub hi hi',← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (hi.sub hi').norm (hi.norm.const_mul _) ?_)
  intro s
  dsimp only
  rw [← sub_mul,norm_mul,norm_mul,← mul_assoc, mul_assoc ‖H-H'‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact ((H-H').norm_coe_le_norm (readLinks s)).trans
    (le_mul_of_one_le_right (norm_nonneg _) (h.vacuum.1 _).2.1)

end JointReading

theorem retainedBeam_replacement {D : ℝ} {b : ℝ} {w : SU2 → ℝ}
    (h : ChiralEntry (cell m B R.L (i+(d+1))) b w)
    {O : GaugeField (cell m B R.L (i+(d+1))*2) → Grassmann (cell m B R.L (i+(d+1)))}
    (ho : Tame O) {H F : C(GaugeField (cell m B R.L i*2),ℂ)}
    (hf : JointReading D (retainedBeam G m B β i (d+1) b w (fun _ => 1))
      (retainedBeam G m B β i (d+1) b w O) (expectation b w O) H F)
    (H' : C(GaugeField (cell m B R.L i*2),ℂ)) :
    ‖expectation b w O - ∫ s, H' (readLinks s) * F (readLinks s) ∂city _‖ ≤
      (‖H-H'‖ * Real.exp (2 * D * Fintype.card (Edge (Site (More (cell m B R.L i)))))) *
      ((∫ s, ‖sourceBeam b w O s‖ ∂city _) /
        ‖∫ s, sourceBeam (N:=cell m B R.L (i+(d+1))) b w (fun _ => 1) s ∂city _‖) := by
  let v := retainedBeam G m B β i (d+1) b w (fun _ => 1)
  let y := retainedBeam G m B β i (d+1) b w O
  have ht (s) : ‖H (readLinks s) * F (readLinks s)‖ = ‖y s‖ / ‖∫ u, v u ∂city _‖ := by
    rw [hf.normalized,hf.test,beamProbability,div_mul_eq_mul_div,
      mul_div_cancel₀ _ (retainedBeam_nonzero G m B β i d h s),norm_div]
  refine (hf.replacement H').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp_rw [ht]
  rw [integral_div]
  have hv := (goldPush_balance G m B β i (d+1) 0 (sourceBeam_read h (tame_const 1)).1).2
  unfold v retainedBeam
  rw [hv]
  exact div_le_div_of_nonneg_right
    (goldPush_norm_integral G m B β i (d+1) 0 (sourceBeam_read h ho).1) (norm_nonneg _)

end
end Paper.Occupied
