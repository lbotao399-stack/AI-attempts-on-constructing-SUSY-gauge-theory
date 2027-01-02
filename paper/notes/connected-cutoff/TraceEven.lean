import TraceStrip

/-! # Covariance of the local trace under signed permutations

Each polynomial term uses the square of the Hermitian Wilson matrix.
A global sign on the matrix disappears, as do the two endpoint signs
in each diagonal entry. The spin and colour sum can then be reindexed
independently at every site.
-/
namespace Paper.Reflection
open YM.CF
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

private def traceReindex (p : Equiv.Perm (Component N)) (s : Component N → ℂ)
    (hs : ∀ i, s i * s i = 1) : FieldOp N →+* FieldOp N where
  toFun A := Matrix.of fun i j => s i * s j * A (p i) (p j)
  map_zero' := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,Matrix.zero_apply,mul_zero]
  map_one' := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.of_apply,Matrix.one_apply_eq,hs,mul_one]
    · simp only [Matrix.of_apply,Matrix.one_apply_ne h,Matrix.one_apply_ne (p.injective.ne h),
        mul_zero]
  map_add' := by
    intro A B
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,Matrix.add_apply,mul_add]
  map_mul' := by
    intro A B
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,Matrix.mul_apply,Finset.mul_sum]
    symm
    refine Fintype.sum_equiv p _ _ fun t => ?_
    calc
      _ = (s t * s t) * (s i * s j * (A (p i) (p t) * B (p t) (p j))) := by ac_rfl
      _ = _ := by rw [hs t,one_mul]

private theorem traceReindex_smul (p : Equiv.Perm (Component N)) (s : Component N → ℂ)
    (hs : ∀ i, s i * s i = 1) (c : ℝ) (A : FieldOp N) :
    traceReindex p s hs (c • A) = c • traceReindex p s hs A := by
  apply Matrix.ext
  intro i j
  change s i * s j * (c • A) (p i) (p j) = (c • traceReindex p s hs A) i j
  rw [Matrix.smul_apply,Matrix.smul_apply,mul_smul_comm]
  rfl

theorem localTraceMatrix_square (A : FieldOp N) (k : ℕ) :
    localTraceMatrix A k = (1/16:ℝ) • (A^2 * rsApprox A k) := by
  rw [localTraceMatrix,approxP,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,
    one_smul,add_sub_cancel_left,smul_mul_assoc,mul_smul_comm,← mul_assoc,← sq]

theorem localTraceMatrix_neg (A : FieldOp N) (k : ℕ) :
    localTraceMatrix (-A) k = localTraceMatrix A k := by
  have he : (-A)^2 = A^2 := by rw [sq,neg_mul_neg,sq]
  simp only [localTraceMatrix_square,rsApprox,rsTerm,slack,he]

/-- No spectral band or regularity hypothesis is needed for the polynomial. -/
theorem localTraceMatrix_signed_perm_pos (p : Equiv.Perm (Component N)) (s : Component N → ℂ)
    (hs : ∀ i, s i * s i = 1) (A B : FieldOp N)
    (h : ∀ i j, B i j = s i * s j * A (p i) (p j)) (k : ℕ) :
    ∀ i j, localTraceMatrix B k i j = s i * s j * localTraceMatrix A k (p i) (p j) := by
  have he : B = traceReindex p s hs A := by
    apply Matrix.ext
    exact h
  have ht : localTraceMatrix B k = traceReindex p s hs (localTraceMatrix A k) := by
    rw [he]
    simp only [localTraceMatrix_square,rsApprox,rsTerm,slack,traceReindex_smul,
      map_sum,map_mul,map_pow,map_sub,map_one]
  intro i j
  rw [ht]
  rfl

theorem localTraceMatrix_signed_perm (p : Equiv.Perm (Component N)) (s : Component N → ℂ)
    (hs : ∀ i, s i * s i = 1) (A B : FieldOp N)
    (h : ∀ i j, B i j = -(s i * s j * A (p i) (p j))) (k : ℕ) :
    ∀ i j, localTraceMatrix B k i j = s i * s j * localTraceMatrix A k (p i) (p j) := by
  rw [← localTraceMatrix_neg B]
  exact localTraceMatrix_signed_perm_pos p s hs A (-B)
    (fun i j => by rw [Matrix.neg_apply,h,neg_neg]) k

section Sites
variable (cut cut' : Lattice N) (u : ℝ) (k : ℕ)
    (U V : GaugeField (N*2)) (p : Equiv.Perm (Component N)) (s : Component N → ℂ)
    (hs : ∀ i, s i * s i = 1) (e : Equiv.Perm (Lattice N))
    (q : Lattice N → Equiv.Perm (Fin 4 × Fin 3))
    (hp : ∀ x a, p (x,a) = (e x,q x a))
include hs hp

/-- The two cuts can differ. The permutation on the twelve internal
components may be chosen separately on each site. -/
private theorem traceSite_reindex
    (ht : ∀ i j, localTraceMatrix (hermitianWilson cut' (fermionLinks V)) k i j =
      s i * s j * localTraceMatrix (hermitianWilson cut (fermionLinks U)) k (p i) (p j))
    (x : Lattice N) : traceSite cut' u k V x = traceSite cut u k U (e x) := by
  unfold traceSite
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) rfl ?_) rfl
  refine Fintype.sum_equiv (q x) _ _ fun a => ?_
  rw [ht,hs,one_mul,hp]

theorem traceSite_signed_perm
    (h : ∀ i j, hermitianWilson cut' (fermionLinks V) i j =
      -(s i * s j * hermitianWilson cut (fermionLinks U) (p i) (p j))) (x : Lattice N) :
    traceSite cut' u k V x = traceSite cut u k U (e x) :=
  traceSite_reindex cut cut' u k U V p s hs e q hp
    (localTraceMatrix_signed_perm p s hs _ _ h k) x

theorem traceSite_signed_perm_pos
    (h : ∀ i j, hermitianWilson cut' (fermionLinks V) i j =
      s i * s j * hermitianWilson cut (fermionLinks U) (p i) (p j)) (x : Lattice N) :
    traceSite cut' u k V x = traceSite cut u k U (e x) :=
  traceSite_reindex cut cut' u k U V p s hs e q hp
    (localTraceMatrix_signed_perm_pos p s hs _ _ h k) x

end Sites
end
end Paper.Reflection
