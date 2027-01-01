import TargetReconstruction.Statements.Generator

/-!
# Generators of turns

All lifts through the identity have the same derivative. On a finite-dimensional
invariant subspace we can therefore differentiate the label in coordinates.
-/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private def velocity (A : ℝ → SL2) : Mat :=
  fun i j => deriv (fun t => (A t).val i j) 0

private lemma trace_zero {A : ℝ → SL2} (h : A 0 = 1)
    (hd : ∀ i j, DifferentiableAt ℝ (fun t => (A t).val i j) 0) :
    velocity A 0 0 + velocity A 1 1 = 0 := by
  have d := ((hd 0 0).hasDerivAt.fun_mul (hd 1 1).hasDerivAt).fun_sub
    ((hd 0 1).hasDerivAt.fun_mul (hd 1 0).hasDerivAt)
  have det (t : ℝ) : (A t).val 0 0 * (A t).val 1 1 - (A t).val 0 1 * (A t).val 1 0 = 1 :=
    (det_fin_two _).symm.trans (A t).property
  simp only [det, h] at d
  simpa [velocity, Matrix.one_apply] using d.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))

private lemma kernel_zero (a b : Mat) (tr : a 0 0 + a 1 1 = 0)
    (h : ∀ y, a * quaternion y + quaternion y * bᵀ = 0) : a = 0 ∧ b = 0 := by
  have hb : bᵀ = -a := by
    have e := h (EuclideanSpace.single 3 1)
    simp +decide [quaternion, Fin.sum_univ_three, PiLp.single_apply] at e
    exact eq_neg_of_add_eq_zero_right e
  have comm (i : Fin 3) : a * pauli i = pauli i * a := by
    have q : quaternion (EuclideanSpace.single i.castSucc 1) = -(I • pauli i) := by
      fin_cases i <;> simp +decide [quaternion, Fin.sum_univ_three, PiLp.single_apply]
    have e := h (EuclideanSpace.single i.castSucc 1)
    rw [q, hb, Matrix.mul_neg, neg_mul_neg, Matrix.mul_smul, Matrix.smul_mul] at e
    exact smul_right_injective Mat I_ne_zero (neg_add_eq_zero.mp e)
  have diag := congrArg (fun m : Mat => m 0 1) (comm 0)
  have upper := congrArg (fun m : Mat => m 0 1) (comm 2)
  have lower := congrArg (fun m : Mat => m 1 0) (comm 2)
  simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] at diag upper lower
  have ha : a = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.zero_apply, Fin.reduceFinMk]
    · linear_combination (tr + diag) / 2
    · linear_combination -upper / 2
    · linear_combination lower / 2
    · linear_combination (tr - diag) / 2
  exact ⟨ha, by simpa [ha] using congrArg Matrix.transpose hb⟩

private lemma product_deriv {F G : ℝ → Mat} {f g : Mat}
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (f i j) 0)
    (hG : ∀ i j, HasDerivAt (fun t => G t i j) (g i j) 0) (i j : Fin 2) :
    HasDerivAt (fun t => (F t * G t) i j) ((f * G 0 + F 0 * g) i j) 0 := by
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hF i k).fun_mul (hG k j)

variable {ρ σ : Fin 4} {A B C D : ℝ → SL2}

private lemma turn_deriv (h : TurnPath ρ σ A B) (y : Space) (i j : Fin 2) :
    HasDerivAt (fun t => quaternion (WithLp.toLp 2 (planar ρ σ t *ᵥ y.ofLp)) i j)
      ((velocity A * quaternion y + quaternion y * (velocity B)ᵀ) i j) 0 := by
  have d := product_deriv (F := fun t => (A t).val * quaternion y) (G := fun t => (B t).valᵀ)
    (f := velocity A * quaternion y) (g := (velocity B)ᵀ)
    (fun i j => by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ =>
        (h.2.2.2.1 i k).1.hasDerivAt.mul_const (quaternion y k j))
    (fun i j => (h.2.2.2.1 j i).2.hasDerivAt) i j
  simp only [show ∀ t, quaternion (WithLp.toLp 2 (planar ρ σ t *ᵥ y.ofLp)) =
    (A t).val * quaternion y * (B t).valᵀ from fun t => h.2.2.2.2 t y]
  simpa [h.1, h.2.1] using d

private lemma velocity_eq (h : TurnPath ρ σ A B) (k : TurnPath ρ σ C D) :
    velocity A = velocity C ∧ velocity B = velocity D := by
  suffices velocity A - velocity C = 0 ∧ velocity B - velocity D = 0 by
    exact ⟨sub_eq_zero.mp this.1, sub_eq_zero.mp this.2⟩
  apply kernel_zero
  · simp only [Matrix.sub_apply]
    linear_combination (trace_zero h.1 fun i j => (h.2.2.2.1 i j).1) -
      (trace_zero k.1 fun i j => (k.2.2.2.1 i j).1)
  · intro y
    rw [Matrix.sub_mul, transpose_sub, Matrix.mul_sub, sub_add_sub_comm, sub_eq_zero]
    exact Matrix.ext fun i j => (turn_deriv h y i j).unique (turn_deriv k y i j)

private def entries (A B : SL2) (i : Bool × Fin 2 × Fin 2) : ℂ :=
  if i.1 then A.val i.2.1 i.2.2 else B.val i.2.1 i.2.2

private lemma polynomial_deriv (h : TurnPath ρ σ A B)
    (p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ) :
    ∃ d, ∀ C D, TurnPath ρ σ C D →
      HasDerivAt (fun t => p.eval (entries (C t) (D t))) d 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun C D _ => ?_⟩
    simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun C D k => by simpa using (ha C D k).fun_add (hb C D k)⟩
  | mul_X p n hp =>
    obtain ⟨a, ha⟩ := hp
    let b := if n.1 then velocity A n.2.1 n.2.2 else velocity B n.2.1 n.2.2
    refine ⟨a * entries 1 1 n + p.eval (entries 1 1) * b, fun C D k => ?_⟩
    have db : HasDerivAt (fun t => entries (C t) (D t) n) b 0 := by
      obtain ⟨e, f⟩ := velocity_eq h k
      simp only [entries, b, e, f]
      split
      · exact (k.2.2.2.1 _ _).1.hasDerivAt
      · exact (k.2.2.2.1 _ _).2.hasDerivAt
    simpa [k.1, k.2.1] using (ha C D k).fun_mul db

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private lemma scalar_deriv (o : Ops V) (ρ σ : Fin 4) (v : V) (r : V →ₗ[ℂ] ℂ) :
    ∃ d, ∀ A B, TurnPath ρ σ A B →
      HasDerivAt (fun t => r (o.rot (A t, B t) v)) d 0 := by
  by_cases h : ∃ A B, TurnPath ρ σ A B
  · obtain ⟨A, B, h⟩ := h
    obtain ⟨p, hp⟩ := o.polynomial v r
    simp only [hp]
    exact polynomial_deriv h p
  · exact ⟨0, fun A B k => (h ⟨A, B, k⟩).elim⟩

private lemma exists_turned (o : Ops V) (ρ σ : Fin 4) (v : V) :
    ∃ s, IsTurned o ρ σ v s := by
  classical
  obtain ⟨W, hW, hv, stable⟩ := o.finite v
  let e := Module.finBasis ℂ W
  choose c hc using fun n => (e.coord n).exists_extend
  choose d hd using fun n => scalar_deriv o ρ σ v (c n)
  refine ⟨∑ n, d n • (e n : V), ?_⟩
  intro A B h r
  have expand (w : W) : r w = ∑ n, c n w * r (e n) := by
    have coord (n) : c n w = e.repr w n := DFunLike.congr_fun (hc n) w
    simpa only [coord, map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply,
      Submodule.subtype_apply] using congrArg (r.comp W.subtype) (e.sum_repr w).symm
  have eq (t : ℝ) : r (o.rot (A t, B t) v) =
      ∑ n, c n (o.rot (A t, B t) v) * r (e n) := expand ⟨_, stable _ v hv⟩
  simp only [eq, map_sum, map_smul, smul_eq_mul]
  exact HasDerivAt.fun_sum fun n _ => (hd n A B h).mul_const (r (e n))

theorem generatorOfRot : GeneratorOfRot := by
  intro V _ _ o ρ σ hρ v
  have h : ρ ≠ σ ∧ ∃ s, IsTurned o ρ σ v s := ⟨hρ, exists_turned o ρ σ v⟩
  rw [turnGenerator, dif_pos h]
  exact h.2.choose_spec

/-- The clause `generator` of `StressLaws` / `CurrentLaws` for the defined generator. -/
theorem generator_turnGenerator (o : Ops V) (G : Points V) :
  ∀ ρ σ, ρ ≠ σ → ∀ A B : ℝ → SL2, A 0 = 1 → B 0 = 1 → (∀ t, A t ∈ {a : SL2 | a.val ∈ unitaryGroup (Fin 2) ℂ} ∧ B t ∈ {b : SL2 | b.val ∈ unitaryGroup (Fin 2) ℂ}) →
    (∀ i j, DifferentiableAt ℝ (fun t => (A t).val i j) 0 ∧ DifferentiableAt ℝ (fun t => (B t).val i j) 0) → (∀ t, Turns (A t) (B t) (planar ρ σ t)) →
    ∀ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => G k x (Function.update u i (o.rot (A t,B t) v))) (G k x (Function.update u i (turnGenerator o ρ σ v))) 0 := by
  intro ρ σ h A B hA hB hu hd ht v k i u x _
  exact generatorOfRot V o ρ σ h v A B ⟨hA, hB, hu, hd, ht⟩ ((G k x).toLinearMap u i)

end
end TargetReconstruction
