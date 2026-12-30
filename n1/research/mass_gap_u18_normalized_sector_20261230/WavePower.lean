import PhysicalSector.GaugeSolutions

/-! Finite complex null waves. Truncation is exact on a prescribed
finite jet and does not introduce a boundary in spacetime. -/
noncomputable section
open LatticeGap
open scoped ContDiff
namespace PhysicalSector

def plane (p : Fin 4 → ℂ) : R4 →L[ℝ] ℂ :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).smulRight (p i)

theorem plane_apply (p : Fin 4 → ℂ) (x : R4) :
    plane p x = ∑ i, (x i : ℂ) * p i := by
  simp [plane, ContinuousLinearMap.sum_apply, Complex.real_smul]

theorem plane_partial (p : Fin 4 → ℂ) (i : Fin 4) (x : R4) :
    partialD i (plane p) x = p i := by
  rw [partialD, ContinuousLinearMap.fderiv, plane_apply]
  simp [Pi.single_apply, apply_ite Complex.ofReal, ite_mul]

def wavePower (p : Fin 4 → ℂ) (n : ℕ) (x : R4) : ℂ :=
  (plane p x)^n / n.factorial

theorem wavePower_smooth (p : Fin 4 → ℂ) (n : ℕ) :
    ContDiff ℝ ∞ (wavePower p n) :=
  ((plane p).contDiff.pow n).div_const _

theorem wavePower_derivative (p : Fin 4 → ℂ) (n : ℕ) (i : Fin 4) :
    partialD i (wavePower p (n+1)) = fun x => p i * wavePower p n x := by
  funext x
  have h : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h' : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hh := ((hasDerivAt_pow (n+1) (plane p x)).div_const (↑(n+1).factorial : ℂ)).comp_hasFDerivAt
    x (plane p).hasFDerivAt
  change fderiv ℝ ((fun z : ℂ => z ^ (n+1) / (↑(n+1).factorial : ℂ)) ∘ plane p)
    x (Pi.single i 1) = p i * ((plane p x)^n / n.factorial)
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nat.add_sub_cancel, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
  have he := plane_partial p i x
  rw [partialD, ContinuousLinearMap.fderiv] at he
  rw [he]
  field_simp
  ring

def wave (p : Fin 4 → ℂ) (n : ℕ) (x : R4) : ℂ :=
  ∑ j ∈ Finset.range (n+1), wavePower p j x

theorem wave_smooth (p : Fin 4 → ℂ) (n : ℕ) : ContDiff ℝ ∞ (wave p n) :=
  ContDiff.sum fun i _ => wavePower_smooth p i

theorem wave_origin (p : Fin 4 → ℂ) (n : ℕ) : wave p n 0 = 1 := by
  rw [wave, Finset.sum_eq_single 0]
  · simp [wavePower]
  · intro j _ hj
    simp [wavePower, zero_pow hj]
  · simp

theorem wave_base (p : Fin 4 → ℂ) : wave p 0 = fun _ => 1 := by
  funext x
  simp [wave, wavePower]

theorem wave_successor (p : Fin 4 → ℂ) (n : ℕ) :
    wave p (n+1) = wave p n + wavePower p (n+1) := by
  funext x
  exact Finset.sum_range_succ _ _

theorem wave_derivative (p : Fin 4 → ℂ) (n : ℕ) (i : Fin 4) :
    partialD i (wave p (n+1)) = fun x => p i * wave p n x := by
  induction n with
  | zero =>
    rw [wave_successor, add_partial (wave_smooth _ _) (wavePower_smooth _ _), wavePower_derivative,
      wave_base]
    funext x
    simp [partialD, wavePower]
  | succ n ih =>
    rw [wave_successor, add_partial (wave_smooth _ _) (wavePower_smooth _ _), ih,
      wavePower_derivative, wave_successor]
    funext x
    simp [mul_add]

#print axioms PhysicalSector.plane
#print axioms PhysicalSector.plane_apply
#print axioms PhysicalSector.plane_partial
#print axioms PhysicalSector.wavePower
#print axioms PhysicalSector.wavePower_smooth
#print axioms PhysicalSector.wavePower_derivative
#print axioms PhysicalSector.wave
#print axioms PhysicalSector.wave_smooth
#print axioms PhysicalSector.wave_origin
#print axioms PhysicalSector.wave_base
#print axioms PhysicalSector.wave_successor
#print axioms PhysicalSector.wave_derivative
end PhysicalSector
