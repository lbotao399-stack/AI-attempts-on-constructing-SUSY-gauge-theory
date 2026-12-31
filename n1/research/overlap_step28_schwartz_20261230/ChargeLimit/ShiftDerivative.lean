import ChargeLimit.Balance
import ChargeLimit.Radii

/-! Differentiating a compact insertion in a Hilbert space, or any
complex Banach target. The derivative acts on the test. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Physical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

lemma apply_interval (G : ℝ → Test) (hG : Continuous G) (f : Test)
    (a b : ℝ) (hf : ∀ x, f x = ∫ s in a..b, G s x) (L : Test →L[ℂ] F) :
    (∫ s in a..b, L (G s)) = L f := by
  have he (u v : ℝ) (h : u ≤ v) (k : Test)
      (hk : ∀ x, k x = ∫ s in u..v, G s x) :
      (∫ s in u..v, L (G s)) = L k := by
    simp_rw [intervalIntegral.integral_of_le h] at hk ⊢
    exact SchwartzKernel.integral_clm G hG k hk (fun m =>
      (((SchwartzKernel.continuous_sn m).comp hG).intervalIntegrable u v).1) L
  rcases le_total a b with h|h
  · exact he a b h f hf
  · have hh := he b a h (-f) (by
      intro x
      change -f x = _
      rw [hf,intervalIntegral.integral_symm,neg_neg])
    rwa [map_neg,intervalIntegral.integral_symm,neg_inj] at hh

lemma partial_compact {f : Test} (hf : HasCompactSupport (⇑f)) (μ : Fin 4) :
    HasCompactSupport (⇑(partialTest f μ)) :=
  IsCompact.of_isClosed_subset hf (isClosed_tsupport _) (SchwartzMap.tsupport_lineDerivOp_subset _ f)

lemma shift_path {f : Test} (hf : HasCompactSupport (⇑f)) (μ : Fin 4) :
    Continuous fun t : ℝ => shiftBy (t • EuclideanSpace.single μ 1) f := by
  obtain ⟨n,hn⟩ := supported.exists hf
  exact (continuous_shiftBy (r:=n) hn).comp (continuous_id.smul continuous_const)

def forward (f : Test) (μ : Fin 4) (t : ℝ) := shiftBy (t • EuclideanSpace.single μ 1) f

@[simp] lemma forward_zero (f : Test) (μ : Fin 4) : forward f μ 0 = f := by
  ext x
  simp [forward]

lemma forward_diff (f : Test) (μ : Fin 4) (t : ℝ) (x : X) :
    HasDerivAt (fun s => forward f μ s x) (-(forward (partialTest f μ) μ t x)) t := by
  let e := (EuclideanSpace.single μ (1:ℝ) : X)
  have hd : HasDerivAt (fun s : ℝ => x - s • e) (-e) t := by
    simpa using (((hasDerivAt_id' t).smul_const e).const_sub x)
  have hd' := ((f.smooth 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
  rw [map_neg] at hd'
  exact hd'

lemma forward_integral (f : Test) (μ : Fin 4) (t : ℝ) (x : X) :
    (f - forward f μ t) x = ∫ s in (0:ℝ)..t, forward (partialTest f μ) μ s x := by
  have hc : Continuous (fun s => -(forward (partialTest f μ) μ s x)) :=
    ((partialTest f μ).continuous.comp (by fun_prop)).neg
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => forward f μ s x) (f':=fun s => -(forward (partialTest f μ) μ s x))
    (fun s _ => forward_diff f μ s x) (hc.intervalIntegrable 0 t)
  rw [forward_zero,intervalIntegral.integral_neg,← neg_sub (f x),neg_inj] at hh
  exact hh.symm

theorem shift_derivative (L : Test →L[ℂ] F) {f : Test}
    (hf : HasCompactSupport (⇑f)) (μ : Fin 4) :
    HasDerivAt (fun t => L (forward f μ t)) (-(L (partialTest f μ))) 0 := by
  let G := forward (partialTest f μ) μ
  have hc : Continuous G := shift_path (partial_compact hf μ) μ
  have hl := L.continuous.comp hc
  have hd := intervalIntegral.integral_hasDerivAt_right (hl.intervalIntegrable 0 0)
    (hl.stronglyMeasurableAtFilter _ _) hl.continuousAt
  have he (t : ℝ) : L (forward f μ t) = L f - ∫ s in (0:ℝ)..t, L (G s) := by
    rw [apply_interval G hc _ _ _ (forward_integral f μ t) L,map_sub,sub_sub_cancel]
  simp_rw [he]
  simpa only [Function.comp_apply,G,forward_zero] using hd.const_sub (L f)

end ChargeLimit.Physical
