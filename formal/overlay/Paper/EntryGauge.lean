import Paper.Entry
import Paper.EntryIntegral
import Paper.Wilson
import Paper.Spatial

/-! # Entry histories with the actual Wilson weight

The two histories can be different away from the identity field.
The sign uses both pairings on every history. The band and the
invertible blocks are needed only at the identity. -/

namespace Paper.Entry
open Matrix NormedSpace MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]

/-- Here D reads the first row, so it is the adjoint of the creation map. -/
theorem evolution (H J : Matrix α α ℂ) (D : Matrix β α ℂ) (R : Matrix β β ℂ)
    (h : H * J = J * H.map star) (d : D * J = R * D.map star) (s : ℝ) :
    D * exp (s • H) * J = R * (D * exp (s • H)).map star := by
  have r : (D * exp (s • H)).map star = D.map star * (exp (s • H)).map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  rw [Matrix.mul_assoc,exp_pair H J h,← Matrix.mul_assoc,d,Matrix.mul_assoc,r]

omit [Fintype β] in
theorem continuous_evolution {X : Type} [TopologicalSpace X]
    (H : X → Matrix α α ℂ) (D : X → Matrix β α ℂ)
    (h : Continuous H) (d : Continuous D) :
    Continuous (Function.uncurry (fun x => fun s : ℝ => D x * exp (s • H x))) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Matrix α α ℂ)
  exact (d.comp continuous_fst).matrix_mul
    (exp_continuous.comp (continuous_snd.smul (h.comp continuous_fst)))

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Strictness at one history suffices after integrating all fine links.
Identification of the two rows with the Wilson compression and extraction
of this determinant from the exterior evolution are separate steps. -/
theorem gauge_integral (N : ℕ+) (b : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c)
    (e : ι × Bool ≃ Fin N.val × α) (f : κ × Bool ≃ α)
    (A B : GaugeField (N*2) → ℝ → Matrix α (Fin N.val × α) ℂ)
    (a : Continuous (Function.uncurry A)) (d : Continuous (Function.uncurry B))
    (p : ∀ U s, A U s * pairing e = pairing f * (A U s).map star)
    (q : ∀ U s, B U s * pairing e = pairing f * (B U s).map star)
    (same : A (trivialField (N*2)) = B (trivialField (N*2)))
    (H : Matrix (Fin N.val × α) (Fin N.val × α) ℂ)
    (band : ∀ i j : Fin N.val, i.val + 1 < j.val → ∀ l k, H (i,l) (j,k) = 0)
    (edge : ∀ i j : Fin N.val, j.val = i.val + 1 →
      IsUnit (H.submatrix (Prod.mk i) (Prod.mk j)))
    (entry : ∀ s : ℝ, ∀ w, A (trivialField (N*2)) s *ᵥ w = 0 →
      ∀ l, (exp (s • H) *ᵥ w) (0,l) = 0)
    {u : ℝ} (hu : 0 < u) :
    0 < ∫ U, wilsonWeight b c U *
      (det (∫ s in Icc (0:ℝ) u, (A U s)ᴴ * B U s)).re ∂gaugeMeasure (N*2) := by
  let K := fun U => ∫ s in Icc (0:ℝ) u, (A U s)ᴴ * B U s
  have ck : Continuous K :=
    continuous_parametric_integral_of_continuous
      (f:=fun U s => (A U s)ᴴ * B U s)
      (a.matrix_conjTranspose.matrix_mul d) isCompact_Icc
  have cn (U) : Continuous (A U) := a.comp (Continuous.prodMk_right U)
  have nn (U) : 0 ≤ (K U).det :=
    integral_sign e f (A U) (B U) (cn U) (d.comp (Continuous.prodMk_right U)) (p U) (q U) u
  let V := trivialField (N*2)
  have strict : (K V).det ≠ 0 := by
    unfold K
    rw [show B V = A V from same.symm]
    apply integral_nonsingular (A V) (cn V)
    exact fun w z => first_exp H band edge hu w fun s hs => entry s w (z s hs)
  let W := wilsonFamily N b hc
  have r : 0 < (K V).det := (nn V).lt_of_ne strict.symm
  have cK := W.continuous.mul (Complex.continuous_re.comp ck.matrix_det)
  exact cK.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
      (fun U => mul_nonneg (W.nonneg U) (Complex.le_def.mp (nn U)).1)
      (mul_pos W.free (Complex.lt_def.mp r).1).ne'

end
end Paper.Entry
