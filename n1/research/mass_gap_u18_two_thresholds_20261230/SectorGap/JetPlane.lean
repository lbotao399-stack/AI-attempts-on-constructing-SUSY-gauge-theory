import SectorGap.JetSymbol
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The homogeneous plane polynomials and their jets

All variables are real. The polarizations and coefficients are complex.
The coordinate derivative is definitionally the one used in Fields.
-/

noncomputable section
open scoped ContDiff
open Complex
namespace SectorGap.Jet

abbrev Point := Fin 4 → ℝ
abbrev Scalar := Point → ℂ

def d (i : Fin 4) (f : Scalar) : Scalar :=
  fun x => fderiv ℝ f x (Pi.single i 1)

def phase (p : Four) : Point →L[ℝ] ℂ :=
  ∑ i, p i • ofRealCLM.comp (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ)

theorem phase_apply (p : Four) (x : Point) : phase p x = ∑ i, p i * (x i : ℂ) := by
  simp [phase,ContinuousLinearMap.sum_apply]

theorem phase_axis (p : Four) (i : Fin 4) : phase p (Pi.single i 1) = p i := by
  rw [phase_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_apply,h]
  · simp

theorem d_const_mul (c : ℂ) {f : Scalar} (h : Differentiable ℝ f) (i : Fin 4) (x : Point) :
    d i (fun y => c * f y) x = c * d i f x := by
  simp only [d,fderiv_const_mul (h x),ContinuousLinearMap.smul_apply,smul_eq_mul]

theorem d_mul (i : Fin 4) {f g : Scalar} (u : Differentiable ℝ f)
    (v : Differentiable ℝ g) (x : Point) :
    d i (fun y => f y * g y) x = f x * d i g x + g x * d i f x := by
  simp only [d,fderiv_mul (u x) (v x),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]

def plane (p : Four) : ℕ → Scalar
  | 0 => fun _ => 1
  | n+1 => fun x => ((n:ℂ)+1)⁻¹ * (phase p x * plane p n x)

/-- The common differentiated factor, including order zero. -/
def prev (p : Four) : ℕ → Scalar
  | 0 => fun _ => 0
  | n+1 => plane p n

theorem succ_ne (n : ℕ) : (n:ℂ)+1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

theorem plane_smooth (p : Four) (n : ℕ) : ContDiff ℝ ∞ (plane p n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact contDiff_const.mul ((phase p).contDiff.mul ih)

theorem plane_diff (p : Four) (n : ℕ) : Differentiable ℝ (plane p n) :=
  (plane_smooth p n).differentiable (by simp)

theorem phase_prev (p : Four) (n : ℕ) (x : Point) :
    phase p x * prev p n x = (n:ℂ) * plane p n x := by
  cases n with
  | zero => simp [prev]
  | succ n => rw [prev,plane,Nat.cast_succ,← mul_assoc,mul_inv_cancel₀ (succ_ne n),one_mul]

theorem plane_formula (p : Four) (n : ℕ) (x : Point) :
    plane p n x = (phase p x)^n / (n.factorial:ℂ) := by
  induction n with
  | zero => simp [plane]
  | succ n ih =>
    simp only [plane,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

theorem d_plane (p : Four) (n : ℕ) (i : Fin 4) (x : Point) :
    d i (plane p n) x = p i * prev p n x := by
  induction n with
  | zero => simp [d,plane,prev]
  | succ n ih =>
    rw [plane,prev,d_const_mul _ ((phase p).differentiable.mul (plane_diff p n)),
      d_mul _ (phase p).differentiable (plane_diff p n),ih]
    have ax : d i (phase p) x = p i := by rw [d,(phase p).fderiv,phase_axis]
    rw [ax,inv_mul_eq_iff_eq_mul₀ (succ_ne n)]
    calc
      _ = p i * (phase p x * prev p n x) + plane p n x * p i := by ring
      _ = _ := by rw [phase_prev]; ring

/-- Paired spin derivatives. -/
def spinD (k : Fin 2 × Fin 2) (f : Scalar) : Scalar :=
  fun x => ∑ i, coeff k.1 k.2 i * d i f x

theorem spinD_plane (k : Fin 2 × Fin 2) (c : ℂ) (p : Four) (n : ℕ) :
    spinD k (fun y => c * plane p n y) =
      fun x => (c * weyl p k.1 k.2) * prev p n x := by
  funext x
  simp only [spinD,d_const_mul _ (plane_diff p n),d_plane]
  rw [← expand,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

def read : List (Fin 2 × Fin 2) → Scalar → ℂ
  | [],f => f 0
  | k::t,f => read t (spinD k f)

theorem read_zero (t : List (Fin 2 × Fin 2)) : read t (fun _ => 0) = 0 := by
  induction t with
  | nil => rfl
  | cons k t ih =>
    have z : spinD k (fun _ => 0) = fun _ => 0 := by funext x; simp [spinD,d]
    rw [read,z,ih]

/-- The exact order is selected. The paired indices give the indicated
spin monomial, with neither a factorial nor a binomial factor. -/
theorem read_plane (u v : Spinor) (c : ℂ) (t : List (Fin 2 × Fin 2)) (n : ℕ) :
    read t (fun x => c * plane (momentum u v) n x) =
      if t.length = n then c * (t.map (fun k => u k.1 * v k.2)).prod else 0 := by
  induction t generalizing n c with
  | nil =>
    cases n <;> simp [read,plane]
  | cons k t ih =>
    rw [read,spinD_plane,at_momentum]
    cases n with
    | zero => simp [prev,read_zero]
    | succ n =>
      simp only [prev,ih]
      simp [mul_assoc]

end SectorGap.Jet

#print axioms SectorGap.Jet.phase_apply
#print axioms SectorGap.Jet.phase_axis
#print axioms SectorGap.Jet.d_const_mul
#print axioms SectorGap.Jet.d_mul
#print axioms SectorGap.Jet.succ_ne
#print axioms SectorGap.Jet.plane_smooth
#print axioms SectorGap.Jet.plane_diff
#print axioms SectorGap.Jet.phase_prev
#print axioms SectorGap.Jet.plane_formula
#print axioms SectorGap.Jet.d_plane
#print axioms SectorGap.Jet.spinD_plane
#print axioms SectorGap.Jet.read_zero
#print axioms SectorGap.Jet.read_plane
