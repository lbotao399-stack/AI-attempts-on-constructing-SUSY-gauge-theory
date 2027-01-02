import Paper.MixedDet

/-! # Strictness at the diagonal history

The entry channel integrates a positive quadratic form in time.
A single zero direction would have to disappear from the entry
row for the entire open time interval. -/

namespace Paper.Entry
open Matrix NormedSpace MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]

/-- The continuous Gram integral is nonsingular if the common kernel is zero. -/
theorem integral_nonsingular (A : ℝ → Matrix β α ℂ) (h : Continuous A) {u : ℝ}
    (obs : ∀ w : α → ℂ, (∀ t ∈ Ioo (0:ℝ) u, A t *ᵥ w = 0) → w = 0) :
    det (∫ t in Icc (0:ℝ) u, (A t)ᴴ * A t) ≠ 0 := by
  intro z
  obtain ⟨w,hw,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  let L : Matrix α α ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => star w ⬝ᵥ M *ᵥ w
      map_add' := by intros; rw [add_mulVec,dotProduct_add]
      map_smul' := by intros; rw [smul_mulVec,dotProduct_smul]; rfl }
  let g (t : ℝ) := (A t)ᴴ * A t
  have cg : Continuous g := h.matrix_conjTranspose.matrix_mul h
  let f := fun t => L.toContinuousLinearMap (g t)
  have cf : Continuous f := L.toContinuousLinearMap.continuous.comp cg
  have nonneg (s : ℝ) : 0 ≤ f s :=
    (posSemidef_conjTranspose_mul_self (A s)).dotProduct_mulVec_nonneg w
  have zero : ∫ t in Icc (0:ℝ) u, (f t).re = 0 := by
    have eq : (∫ t in Icc (0:ℝ) u, (f t).re) = (∫ t in Icc (0:ℝ) u, f t).re :=
      integral_re cf.integrableOn_Icc
    rw [eq]
    unfold f
    rw [L.toContinuousLinearMap.integral_comp_comm cg.integrableOn_Icc]
    change (star w ⬝ᵥ (∫ t in Icc (0:ℝ) u, (A t)ᴴ * A t) *ᵥ w).re = 0
    rw [k,dotProduct_zero,Complex.zero_re]
  apply hw
  apply obs
  intro s hs
  by_contra ne
  have v : 0 < (f s).re := by
    change 0 < (star w ⬝ᵥ ((A s)ᴴ * A s) *ᵥ w).re
    rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_conjTranspose,star_star]
    exact (Complex.lt_def.mp (dotProduct_star_self_pos_iff.mpr ne)).1
  have r : Continuous (fun t => (f t).re) := Complex.continuous_re.comp cf
  have pos : 0 < ∫ t in Icc (0:ℝ) u, (f t).re := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun t => (Complex.le_def.mp (nonneg t)).1) r.integrableOn_Icc]
    exact Measure.measure_pos_of_mem_nhds volume (x:=s)
      (inter_mem (r.continuousAt.eventually_ne v.ne') (Icc_mem_nhds hs.1 hs.2))
  exact pos.ne' zero

variable [DecidableEq β] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Real time evolution preserves the paired structure. -/
theorem exp_pair (H J : Matrix α α ℂ) (r : H * J = J * H.map star) (s : ℝ) :
    exp (s • H) * J = J * (exp (s • H)).map star := by
  have h : SemiconjBy J (s • (H.map star)) (s • H) := by
    rw [SemiconjBy,mul_smul_comm,smul_mul_assoc,r]
  letI := NormedAlgebra.restrictScalars ℚ ℝ (Matrix α α ℂ)
  have p := h.exp_right.eq.symm
  have e : (exp (s • H)).map star = exp (s • H.map star) := by
    rw [← conjTranspose_transpose,← exp_conjTranspose,← exp_transpose,
      conjTranspose_smul,star_trivial,transpose_smul,conjTranspose_transpose]
  rwa [e]

/-- Collapse both spin directions of a boundary pair only after taking the adjoint. -/
theorem channel (e : ι × Bool ≃ α) (f : κ × Bool ≃ β)
    (A B : Matrix β α ℂ)
    (p : A * pairing e = pairing f * A.map star)
    (q : B * pairing e = pairing f * B.map star) :
    Aᴴ * B * pairing e = pairing e * (Aᴴ * B).map star := by
  have r := congrArg Matrix.transpose p
  rw [transpose_mul,transpose_mul,(pair_laws e).1,(pair_laws f).1,
    Matrix.neg_mul,Matrix.mul_neg,neg_inj] at r
  have d : Aᴴ * pairing f = pairing e * (Aᴴ).map star := by
    rw [← conjTranspose_transpose,conjTranspose_conjTranspose,r]
    rfl
  have a : (Aᴴ * B).map star = (Aᴴ).map star * B.map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  rw [Matrix.mul_assoc,q,← Matrix.mul_assoc,d,Matrix.mul_assoc,a]

/-- The integral of a real-linear relation is again a solution. -/
theorem integral_pair (J : Matrix α α ℂ) (K : ℝ → Matrix α α ℂ) (h : Continuous K)
    (r : ∀ s, K s * J = J * (K s).map star) (u : ℝ) :
    (∫ t in Icc (0:ℝ) u, K t) * J = J * (∫ t in Icc (0:ℝ) u, K t).map star := by
  let L : Matrix α α ℂ →ₗ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M * J - J * Mᴴᵀ
      map_add' := by
        intros
        rw [add_mul,conjTranspose_add,transpose_add,mul_add]
        abel
      map_smul' := by
        intros
        rw [smul_mul_assoc,conjTranspose_smul,star_trivial,transpose_smul,mul_smul_comm,
          ← smul_sub]; rfl }
  have z : ∀ s, L.toContinuousLinearMap (K s) = 0 := by
    intro s
    exact sub_eq_zero.mpr (r s)
  have a := L.toContinuousLinearMap.integral_comp_comm
    (h.integrableOn_Icc (μ:=volume) (a:=0) (b:=u))
  simp only [z,integral_zero] at a
  exact sub_eq_zero.mp a.symm

/-- No sign cancellation between two independent histories. -/
theorem integral_sign (e : ι × Bool ≃ α) (f : κ × Bool ≃ β)
    (A B : ℝ → Matrix β α ℂ) (a : Continuous A) (b : Continuous B)
    (p : ∀ s, A s * pairing e = pairing f * (A s).map star)
    (q : ∀ s, B s * pairing e = pairing f * (B s).map star) (u : ℝ) :
    0 ≤ det (∫ t in Icc (0:ℝ) u, (A t)ᴴ * B t) :=
  mixed_det e _ (integral_pair _ _ (a.matrix_conjTranspose.matrix_mul b)
    (fun s => channel e f _ _ (p s) (q s)) u)

end
end Paper.Entry
