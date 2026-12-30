import PhysicalSector.WavePower

/-! The radial primitive divides each degree by its degree plus two.
All fields are smooth on the full real spacetime, including the origin. -/
noncomputable section
open LatticeGap
open scoped ContDiff
namespace PhysicalSector

variable {f g : R4 → ℂ}

theorem scale_partial (hf : ContDiff ℝ ∞ f) (c : ℂ) (i : Fin 4) :
    partialD i (c • f) = c • partialD i f := by
  funext x
  unfold partialD
  rw [show c • f = (fun y => c • f y) by rfl, fderiv_const_smul ((hf.differentiable (by norm_num)) x)]
  rfl

theorem product_partial (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 4) (x : R4) :
    partialD i (fun y => f y * g y) x = f x * partialD i g x + g x * partialD i f x := by
  unfold partialD
  rw [fderiv_mul ((hf.differentiable (by norm_num)) x) ((hg.differentiable (by norm_num)) x)]
  rfl

theorem wavePower_succ (p : Fin 4 → ℂ) (n : ℕ) (x : R4) :
    plane p x * wavePower p n x = ((n:ℂ)+1) * wavePower p (n+1) x := by
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h0 : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [wavePower, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp [h0, h]
  ring

theorem radial_primitive (p : Fin 4 → ℂ) (n : ℕ) :
    ∃ f g : R4 → ℂ, ContDiff ℝ ∞ f ∧
      (∀ i x, partialD i f x = p i * g x) ∧
      ∀ x, 2 * f x + plane p x * g x = wave p n x := by
  induction n with
  | zero =>
    refine ⟨fun _ => 2⁻¹, 0, contDiff_const, fun i x => ?_, fun x => ?_⟩
    · simp [partialD]
    norm_num [wave_base]
  | succ n ih =>
    obtain ⟨f,g,hf,hd,he⟩ := ih
    let c := ((n:ℂ)+3)⁻¹
    refine ⟨f + c • wavePower p (n+1), g + c • wavePower p n,
      hf.add ((wavePower_smooth p (n+1)).const_smul c), fun i x => ?_, fun x => ?_⟩
    · have hc : ContDiff ℝ ∞ (c • wavePower p (n+1)) := (wavePower_smooth p (n+1)).const_smul c
      rw [add_partial hf hc, scale_partial
        (wavePower_smooth p (n+1)) c, wavePower_derivative, Pi.add_apply, hd, Pi.add_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [wave_successor p n, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← he]
    have h : (n:ℂ)+3 ≠ 0 := by exact_mod_cast (by omega : n+3 ≠ 0)
    unfold c
    field_simp
    linear_combination wavePower_succ p n x

#print axioms PhysicalSector.scale_partial
#print axioms PhysicalSector.product_partial
#print axioms PhysicalSector.wavePower_succ
#print axioms PhysicalSector.radial_primitive
end PhysicalSector
