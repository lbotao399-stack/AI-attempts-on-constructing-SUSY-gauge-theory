import Paper.CenterGap
import Paper.Constraint
import Paper.Fluctuation

/-! # The discarded fermion at the actual two lattice spacings

The padded operator K is one on the lifted output space. Integrating
that factor at unit mass costs one in the reference normalization.
The cap and the bound do not depend on the position of any seam. -/

namespace Paper.Center
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A lower bound on the quadratic form excludes a kernel. -/
lemma unit_of_gap (A : Matrix n n ℂ) {δ : ℝ} (p : 0<δ) (g : HasGap δ A) : IsUnit A.det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨v,hv,t⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have k := g v
  rw [t,dotProduct_zero,Complex.zero_re,← sq,sq_eq] at k
  exact (not_lt_of_ge k) (mul_pos p (Complex.lt_def.mp (dotProduct_star_self_pos_iff.mpr hv)).1)

/-- Split the norm using the orthogonal complement, with no loss
in the lower bound as long as it is at most one. -/
lemma discard_gap (Q : Matrix m n ℂ) (B D : Matrix n n ℂ)
    (q : Q*Qᵀ=1) (a : Qᴴ=Qᵀ) (b : B=1-Qᵀ*Q)
    {δ : ℝ} (p : δ≤1) (g : HasGap δ (D+Qᵀ*Q)) :
    HasGap δ (B*D*B+Qᵀ*Q) := by
  obtain ⟨_,bb,l,_,i⟩ := Compression.projection Q B q b
  have y : star B=B := by rw [b,star_sub,star_one,star_eq_conjTranspose,← a,
    conjTranspose_mul,conjTranspose_conjTranspose]
  intro v
  have w : form' (Qᵀ*Q) v = sq (Q *ᵥ v) := by rw [← a,rect_square]
  have s : sq v=sq (B *ᵥ v)+sq (Q *ᵥ v) := by
    rw [← form_one,← form_square,y,bb,← w,← form'_add,i]
  have k : form' (B*D*B) v = form' D (B *ᵥ v) := by
    have h := form_mul B (D*B) v
    rw [y,← mul_assoc,← mulVec_mulVec] at h
    exact h
  have t := g (B *ᵥ v)
  change _ * sq _ ≤ form' _ _ at t
  rw [form'_add,← a,rect_square,mulVec_mulVec,l,zero_mulVec] at t
  have z : sq (0 : m → ℂ)=0 := by simp [sq]
  change _ * sq _ ≤ form' _ _
  rw [s,form'_add,w,k]
  linarith [mul_le_mul_of_nonneg_right p (sq_nonneg' (Q *ᵥ v))]

variable {N : ℕ+}

/-- Strictly positive normalized Majorana integral for either fluctuation
matrix. The proof applies even when the matrix is not normal. -/
lemma normalized (K : FieldOp N) {δ : ℝ} (p : 0<δ) (g : HasGap δ K)
    (t : Kᵀ*onSpin chargeConj=onSpin chargeConj*K)
    (a : star K*onSpin gammaFive=onSpin gammaFive*K) :
    let z := berezin (gaussian (onSpin chargeConj*K))/massIntegral N
    0<z ∧ z^2=K.det := by
  intro z
  have h : onSpin (N:=N) gammaFive*onSpin gammaFive=1 := by rw [spin_mul,five_sq,spin_one]
  have f : IsSelfAdjoint (onSpin (N:=N) gammaFive) := five_hermitian
  have s : (onSpin (N:=N) gammaFive)ᵀ*onSpin chargeConj=onSpin chargeConj*onSpin gammaFive := by
    rw [spin_transpose,five_transpose,five_comm]
  have j : IsSelfAdjoint (onSpin gammaFive*K) := by
    change star _=_
    rw [star_mul,f,a]
  unfold z
  rw [Majorana.normalize]
  refine ⟨Majorana.positive _ _ _ _ charge_ne h f s j t Majorana.grade.1 Majorana.grade.2 ?_,
    Majorana.square _ _ _ _ charge_ne h f s j t⟩
  intro v hv
  refine lt_of_lt_of_le (mul_pos p ?_) (g v)
  rw [← sq,sq_eq]
  exact (Complex.lt_def.mp (Matrix.dotProduct_star_self_pos_iff.mpr hv)).1

variable (c : Lattice (N*3)) (U : GaugeField (N*3*2))

lemma transpose_spin (S : Matrix (Fin 4) (Fin 4) ℂ) :
    (blockGluino U)ᵀ*(onSpin S : FieldOp N)=(onSpin S : FieldOp (N*3))*(blockGluino U)ᵀ := by
  have h := congrArg Matrix.transpose (blockGluino_spin U Sᵀ)
  simpa only [transpose_mul,spin_transpose,transpose_transpose] using h

lemma regular (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    Regular (fermionLinks U) := fun y i j n => (small U h y i j n).trans (by norm_num)

lemma hermitian (h : Regular (fermionLinks U)) :
    star (overlap c (fermionLinks U))*onSpin gammaFive=onSpin gammaFive*overlap c (fermionLinks U) := by
  have a : IsSelfAdjoint (onSpin (N:=N*3) gammaFive) := five_hermitian
  have e : onSpin gammaFive*overlap c (fermionLinks U)=onSpin gammaFive-chiralGenerator c (fermionLinks U) := by
    rw [chiralGenerator,mul_sub,mul_one,sub_sub_cancel]
  have r : IsSelfAdjoint (onSpin gammaFive*overlap c (fermionLinks U)) := e.symm ▸
    a.sub (generator_hermitian c (fermionLinks U) h)
  change star _ = _ at r
  rw [star_mul,a] at r
  exact r

lemma symmetry (h : Regular (fermionLinks U)) :
    let Q := blockGluino U
    let B := 1-Qᵀ*Q
    let K := B * overlap c (fermionLinks U) * B + Qᵀ*Q
    Kᵀ*onSpin chargeConj=onSpin chargeConj*K ∧ star K*onSpin gammaFive=onSpin gammaFive*K := by
  intro Q B K
  have w (S : Matrix (Fin 4) (Fin 4) ℂ) : Qᵀ*Q*onSpin S=onSpin S*(Qᵀ*Q) := by
    unfold Q
    rw [Matrix.mul_assoc,← blockGluino_spin,← Matrix.mul_assoc,transpose_spin,Matrix.mul_assoc]
  have f (S : Matrix (Fin 4) (Fin 4) ℂ) : B*onSpin S=onSpin S*B := by
    unfold B
    rw [sub_mul,mul_sub,one_mul,mul_one,w]
  have t : Bᵀ=B := (Compression.projection Q B (orthonormal U) rfl).1
  have e : star (Qᵀ*Q) = Qᵀ*Q := by
    unfold Q
    rw [← real,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
  have a : star B=B := by unfold B; rw [star_sub,star_one,e]
  unfold K
  constructor
  · rw [transpose_add,transpose_mul,transpose_mul,t,transpose_mul,transpose_transpose,add_mul,mul_add,w,
      mul_assoc _ _ (onSpin _),mul_assoc _ B,f,← mul_assoc (overlap _ _)ᵀ,overlap_transpose _ _ h]
    simp only [← mul_assoc,f]
  · rw [star_add,star_mul,star_mul,a,e,add_mul,mul_add,w,
      mul_assoc _ _ (onSpin _),mul_assoc _ B,f,← mul_assoc (star _),hermitian _ _ h]
    simp only [← mul_assoc,f]

/-- The exact physical-background integral over all discarded modes.
The only denominator on the left is the fixed unit-mass integral. -/
theorem integrate (h : ∀ y i j, i≠j → size (plaquette U y i j) ≤ 1/2^30) :
    let C := onSpin (N:=N*3) chargeConj
    let F := onSpin (N:=N) chargeConj
    let Q := blockGluino U
    let B := 1-Qᵀ*Q
    let D := overlap c (fermionLinks U)
    let K := B*D*B+Qᵀ*Q
    let X := Qᵀ-K⁻¹*(B*D*Qᵀ)
    let L := Q*D*X
    let z := berezin (gaussian (C*K))/massIntegral (N*3)
    HasGap (1/2^30) K ∧ 0<z ∧ z^2=K.det ∧
    ∀ O : Grassmann N, berezin (gaussian (C*D) * subst Q O)/massIntegral (N*3) =
      z * (berezin (gaussian (F*L)*O)/massIntegral N) := by
  intro C F Q B D K X L z
  have g : HasGap (1/2^30) K := discard_gap Q B D (orthonormal U) (real U) rfl
    (by norm_num) (penalty_gap c U h)
  have r := regular U h
  obtain ⟨t,a⟩ := symmetry c U r
  obtain ⟨p,s⟩ := normalized K (by norm_num : (0:ℝ)<1/2^30) g t a
  refine ⟨g,p,s,fun O => ?_⟩
  exact Compression.observable Q B D K C F (orthonormal U) rfl rfl (unit_of_gap K (by norm_num) g)
    (blockGluino_spin U _).symm (transpose_spin U _) (overlap_transpose _ _ r)
    field_unit charge_transpose field_unit charge_transpose O

end
end Paper.Center
