import TargetHeat

/-! # Step 05. Strictly local approximants to the gauge-dependent trace

Use the same block-polynomial approximants as the bare adjoint projection.
The statement controls each diagonal matrix element before any gauge integral. -/

namespace Paper.Reflection
open Matrix YM.CF YM.CF.Lat
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N : ℕ+}

private lemma absolute_sign {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Op ι} (hs : Safe A) :
    cfc (fun x : ℝ => |x|) A = A * polarity A := by
  have ha := Matrix.isHermitian_iff_isSelfAdjoint.mpr hs.self
  have he : A = spectral ha.eigenvectorUnitary ha.eigenvalues := ha.spectral_theorem
  rw [polarity_is hs, ha.cfc_eq, ha.cfc_eq]
  change spectral ha.eigenvectorUnitary (fun i => |ha.eigenvalues i|) =
    A * spectral ha.eigenvectorUnitary (Real.sign ∘ ha.eigenvalues)
  conv_rhs => lhs; rw [he]
  rw [spectral_mul]
  apply congrArg (spectral ha.eigenvectorUnitary)
  funext i
  simp only [Pi.mul_apply, Function.comp_apply]
  rcases lt_trichotomy (ha.eigenvalues i) 0 with h|h|h
  · rw [abs_of_neg h, Real.sign_of_neg h, mul_neg_one]
  · simp [h]
  · rw [abs_of_pos h, Real.sign_of_pos h, mul_one]

/-- Truncation after k binomial coefficients is a polynomial of degree at
most 2k in the Wilson kernel, with zero polynomial at k = 0. -/
noncomputable def localTraceMatrix (A : FieldOp N) (k : ℕ) : FieldOp N :=
  A * ((2:ℝ) • approxP A k - 1)

theorem trace_locality (cut : Lattice N) (k : ℕ) :
    Strict (K := SU2) (n := Fin 3) (N := N)
      (fun U => localTraceMatrix (hermitianWilson cut U) k) (2+k*2) := by
  have q := (Hlocal adjointHom cut).times
    (((approximateLocal adjointHom cut k).scale 2).sb (Strict.unit _))
  rw [show 1+(1+k*2) = 2+k*2 by omega] at q
  simp only [hermitian_is] at q
  exact q

theorem local_trace_error (cut : Lattice N) (U : GaugeField N) (h : Regular U) (k : ℕ) :
    ‖cfc (fun t : ℝ => |t|) (hermitianWilson cut U) - localTraceMatrix (hermitianWilson cut U) k‖
      ≤ 8192 * rho^k := by
  have hs := band adjointHom U cut (plaq_regular _ h)
  rw [hermitian_is] at hs
  let A := hermitianWilson cut U
  have p : ‖projector A - approxP A k‖ ≤ 256 * rho^k := by
    refine (projector_tail k hs.good rho_lt).trans ?_
    calc
      _ ≤ (16/32) * (rho^k * (1-rho)⁻¹) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs.bound (by norm_num))
          (mul_nonneg (pow_nonneg rho_pos.le _) (inv_nonneg.mpr (sub_nonneg.mpr rho_lt.le)))
      _ = _ := by rw [show (1-rho)⁻¹=512 by norm_num [rho]]; ring
  have e : polarity A - ((2:ℝ) • approxP A k - 1) =
      (2:ℝ) • (projector A - approxP A k) := by
    unfold projector
    module
  rw [absolute_sign hs, localTraceMatrix, ← mul_sub, e]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  refine (mul_le_mul hs.bound (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

/-- The matrix entry at either link configuration can be evaluated using
the same strictly local truncation. Distances are on the gluino lattice. -/
theorem absolute_entry_stability (cut : Lattice N) (U V : GaugeField (N*2))
    (hu : Regular (fermionLinks U)) (hv : Regular (fermionLinks V)) (p q : Component N)
    (k : ℕ) (h : YM.Lattice.Agrees (within p.1 (2+k*2)) (fermionLinks U) (fermionLinks V)) :
    ‖cfc (fun t : ℝ => |t|) (hermitianWilson cut (fermionLinks U)) p q -
      cfc (fun t : ℝ => |t|) (hermitianWilson cut (fermionLinks V)) p q‖ ≤ 16384 * rho^k := by
  let A := fun W => hermitianWilson cut (fermionLinks W)
  let M := fun W => cfc (fun t : ℝ => |t|) (A W)
  let B := fun W => localTraceMatrix (A W) k
  have hh : B U p q = B V p q := (trace_locality cut k).localU p q _ _ h
  have he (W) (hw : Regular (fermionLinks W)) :
      ‖M W p q - B W p q‖ ≤ 8192 * rho^k :=
    (norm_entry (M W - B W) p q).trans (local_trace_error cut _ hw k)
  calc
    _ = ‖M U p q - B U p q - (M V p q - B V p q)‖ := by
      rw [hh, sub_sub_sub_cancel_right]
    _ ≤ 8192 * rho^k + 8192 * rho^k :=
      (norm_sub_le _ _).trans (add_le_add (he U hu) (he V hv))
    _ = _ := by ring

-- Local approximation of the full prefactor

/-- The logarithm of the actual heat weight differs from the sum of local
diagonals and the universal scalar by the two explicit volume terms below. -/
theorem local_log_weight_error (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    let A := hermitianWilson cut (fermionLinks U)
    |(Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2 -
      (u / 4 * (Matrix.trace (localTraceMatrix A k)).re - 6 * (N.val:ℝ)^4 * Real.log 2)| ≤
        6 * (N.val:ℝ)^4 * (Real.exp (-u * Real.sqrt (1/2)) + 4096 * u * rho^k) := by
  intro A
  let D := cfc (fun x : ℝ => |x|) A - localTraceMatrix A k
  have htr : |(Matrix.trace D).re| ≤ 12 * (N.val:ℝ)^4 * (8192 * rho^k) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Matrix.trace]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Component N, 8192 * rho^k :=
        Finset.sum_le_sum fun i _ => (norm_entry D i i).trans (local_trace_error cut _ h k)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Component, Lattice,
          Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        push_cast
        ring
  let P := (Matrix.trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) A)).re / 2
  let V := (Matrix.trace (cfc (fun x : ℝ => |x|) A)).re
  let C := 6 * (N.val:ℝ)^4 * Real.log 2
  have hr : P - (u/4*V - C) ∈ Set.Icc 0 (6 * (N.val:ℝ)^4 * Real.exp (-u * Real.sqrt (1/2))) :=
    fine_weight_bound cut U h hu
  have eq : P - (u/4 * (Matrix.trace (localTraceMatrix A k)).re - C) =
      (P - (u/4*V - C)) + u/4 * (Matrix.trace D).re := by
    simp only [D, V, Matrix.trace_sub, Complex.sub_re]
    ring
  change |P - (u/4 * (Matrix.trace (localTraceMatrix A k)).re - C)| ≤ _
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hr.1, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u/4)]
  exact (add_le_add hr.2 (mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ u/4))).trans
    (le_of_eq (by ring))
end Paper.Reflection
