import ActualU2QuaternionicBasis

/-! Exact quaternionic paired-frame supplier on the already identified
literal Target's original linked occupied projection. This is the
finite-dimensional geometric input to the historical occupied-raw Ward
identity, not that identity itself. -/
namespace Step17Source.Occupied.Native
noncomputable section
open Matrix Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
open Step17Source.Occupied.Reindex
open XuGap.ActualU2QuaternionicBasis
open XuGap.ActualFiniteSU2OverlapU01 (Op Slot liftSpin spinJ polarity wilsonH)
variable (N : ℕ+)

def J : Op N.val := liftSpin spinJ

/-- Exact historical U02 occupied projector, specialized to the actual
linked underlying U01 configuration. -/
def occupiedLinked (U : Paper.GaugeField (N*2)) : Op N.val :=
  (1/2:ℂ) • (1+polarity (wilsonH (linkedConfig N U)))

def ownerPi (U : Paper.GaugeField (N*2)) : Paper.FieldOp N :=
  YM.CF.projector (Paper.hermitianWilson (targetCut N) (Paper.fermionLinks U))

theorem reindex_J :
    reindexOp N (targetCut N) (J N) = Paper.onSpin Paper.realForm := by
  rw [J,spin_equal]
  rfl

theorem reindex_conj (A : Op N.val) :
    reindexOp N (targetCut N) (A.map star) = (reindexOp N (targetCut N) A).map star := by
  apply reindex_ext N (targetCut N)
  intro p q
  rw [Matrix.map_apply,reindex_entry,Matrix.map_apply,reindex_entry]

theorem reindex_transpose (A : Op N.val) :
    reindexOp N (targetCut N) Aᵀ = (reindexOp N (targetCut N) A)ᵀ := by
  apply reindex_ext N (targetCut N)
  intro p q
  rw [Matrix.transpose_apply,reindex_entry,Matrix.transpose_apply,reindex_entry]

theorem J_real : (J N).map star = J N := by
  apply (reindexOp N (targetCut N)).injective
  rw [reindex_conj,reindex_J,Paper.spin_conj]
  congr 1
  exact YM.CF.spinJ_real

theorem J_transpose : (J N)ᵀ = -J N := by
  apply (reindexOp N (targetCut N)).injective
  rw [reindex_transpose,map_neg,reindex_J,Paper.spin_transpose,← Paper.spin_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Paper.realForm]

theorem J_square : J N * J N = -1 := by
  apply (reindexOp N (targetCut N)).injective
  rw [map_mul,map_neg,map_one,reindex_J,Paper.spin_mul]
  change Paper.onSpin (YM.CF.spinJ * YM.CF.spinJ) = _
  rw [YM.CF.spinJ_sq,Paper.spin_neg,Paper.spin_one]

theorem occupied_reindex (U : Paper.GaugeField (N*2)) :
    reindexOp N (targetCut N) (occupiedLinked N U) = ownerPi N U :=
  projector_equal N U

theorem ownerPi_projection (U : Paper.GaugeField (N*2)) (h : Paper.Regular (Paper.fermionLinks U)) :
    IsStarProjection (ownerPi N U) := by
  unfold ownerPi
  have band := YM.CF.Lat.band Paper.adjointHom (Paper.fermionLinks U) (targetCut N)
    (Paper.plaq_regular _ h)
  rw [Paper.hermitian_is] at band
  exact band.projection

theorem occupied_projection (U : Paper.GaugeField (N*2)) (h : Paper.Regular (Paper.fermionLinks U)) :
    IsStarProjection (occupiedLinked N U) := by
  have hp := ownerPi_projection N U h
  constructor
  · apply (reindexOp N (targetCut N)).injective
    have e := hp.1
    change ownerPi N U * ownerPi N U = ownerPi N U at e
    simpa only [map_mul,occupied_reindex] using e
  · apply (reindexOp N (targetCut N)).injective
    have e := hp.2
    change star (ownerPi N U) = ownerPi N U at e
    simpa only [reindex_star,occupied_reindex] using e

/-- Exact identity between the Wilson occupied projector and overlap D.
No inverse of D, only Safe band for Wilson H. -/
theorem ownerPi_split (U : Paper.GaugeField (N*2)) (h : Paper.Regular (Paper.fermionLinks U)) :
    ownerPi N U =
      (1/2:ℝ) • (1 - Paper.onSpin Paper.gammaFive) +
      Paper.onSpin Paper.gammaFive * Paper.overlap (targetCut N) (Paper.fermionLinks U) := by
  have band := YM.CF.Lat.band Paper.adjointHom (Paper.fermionLinks U) (targetCut N)
    (Paper.plaq_regular _ h)
  rw [Paper.hermitian_is] at band
  unfold ownerPi YM.CF.projector Paper.overlap
  rw [Paper.polarity_is band,Matrix.mul_smul,mul_add,mul_one,← mul_assoc,Paper.spin_mul,
    Paper.five_sq,Paper.spin_one,one_mul]
  module

theorem ownerPi_quaternionic (U : Paper.GaugeField (N*2)) (h : Paper.Regular (Paper.fermionLinks U)) :
    ownerPi N U * Paper.onSpin Paper.realForm =
      Paper.onSpin Paper.realForm * (ownerPi N U).map star := by
  rw [ownerPi_split N U h]
  have hsum : ∀ A B : Paper.FieldOp N, (A+B).map star=A.map star+B.map star :=
    fun A B => (starRingEnd ℂ).mapMatrix.map_add A B
  have hsub : ∀ A B : Paper.FieldOp N, (A-B).map star=A.map star-B.map star :=
    fun A B => (starRingEnd ℂ).mapMatrix.map_sub A B
  have hmul : ∀ A B : Paper.FieldOp N, (A*B).map star=A.map star*B.map star :=
    fun A B => (starRingEnd ℂ).mapMatrix.map_mul A B
  have hs : ∀ (r : ℝ) (A : Paper.FieldOp N), (r • A).map star=r • (A.map star) := by
    intro r A; ext p q; simp
  have hone : (1:Paper.FieldOp N).map star=1 := (starRingEnd ℂ).mapMatrix.map_one
  rw [hsum,hs,hsub,hone,hmul,Paper.spin_conj,Paper.five_conj]
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one]
  congr 1
  · rw [Paper.spin_mul,Paper.spin_mul,Paper.five_real]
  · rw [mul_assoc,← Paper.overlap_conj _ _ h,← mul_assoc (Paper.onSpin Paper.gammaFive),
      ← mul_assoc (Paper.onSpin Paper.realForm),Paper.spin_mul,Paper.spin_mul,Paper.five_real]

theorem actual_occupied_quaternionic (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    occupiedLinked N U * J N = J N * (occupiedLinked N U).map star := by
  apply (reindexOp N (targetCut N)).injective
  rw [map_mul,map_mul,reindex_conj,occupied_reindex,reindex_J]
  exact ownerPi_quaternionic N U ((Paper.wilsonFamily N β hc).regular U hw)

-- Adapted from the original historical ActualU2NativeQuaternionicBasis:
-- the old analytic source prerequisites are now supplied by the exact
-- actual Target kernel and regular domain, not a separate gauge law.
abbrev Euc := EuclideanSpace ℂ (Slot N.val)
def cvec (x:Euc N):Euc N := (WithLp.equiv 2 (Slot N.val→ℂ)).symm (fun i=>star (x i))
def antiunitary (x:Euc N):Euc N := Matrix.toEuclideanLin (J N) (cvec N x)
theorem cvec_apply (x:Euc N) (i:Slot N.val):cvec N x i=star (x i) := rfl
theorem cvec_square (x:Euc N):cvec N (cvec N x)=x := by ext i; simp [cvec_apply]
theorem cvec_neg (x:Euc N):cvec N (-x)= -cvec N x := by ext i; simp [cvec_apply]
theorem cvec_inner (x y:Euc N):⟪cvec N x,cvec N y⟫_ℂ=star ⟪x,y⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_sum,star_mul,star_star,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  change cvec N y i*star (cvec N x i)=x i*star (y i)
  rw [cvec_apply,cvec_apply,star_star,mul_comm]
theorem conjugate_matrix_vector (A:Op N.val) (x:Euc N):
    cvec N (Matrix.toEuclideanLin A x)=Matrix.toEuclideanLin (A.map star) (cvec N x) := by
  ext i
  rw [cvec_apply]
  change star ((A *ᵥ fun j=>x j) i)=((A.map star) *ᵥ fun j=>cvec N x j) i
  simp only [Matrix.mulVec,dotProduct,star_sum,star_mul,Matrix.map_apply,cvec_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
theorem J_star_mul : star (J N)*J N=1 := by
  have hstar:star (J N)= -(J N) := by
    rw [Matrix.star_eq_conjTranspose]
    change ((J N).map star)ᵀ=_
    rw [J_real,J_transpose]
  rw [hstar,neg_mul,J_square,neg_neg]
theorem antiunitary_square (x:Euc N):antiunitary N (antiunitary N x)= -x := by
  unfold antiunitary
  rw [conjugate_matrix_vector,J_real,cvec_square]
  ext i
  simp only [Matrix.toLpLin_apply]
  change (J N *ᵥ (J N *ᵥ fun j=>x j)) i=_
  rw [Matrix.mulVec_mulVec,J_square,Matrix.neg_mulVec,Matrix.one_mulVec]
  rfl
theorem antiunitary_neg (x:Euc N):antiunitary N (-x)= -antiunitary N x := by
  rw [antiunitary,cvec_neg,map_neg,antiunitary]
theorem antiunitary_inner (x y:Euc N):
    ⟪antiunitary N x,antiunitary N y⟫_ℂ=star ⟪x,y⟫_ℂ := by
  unfold antiunitary
  rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hh:Matrix.toEuclideanLin (J N).conjTranspose (Matrix.toEuclideanLin (J N) (cvec N y))=cvec N y := by
    ext i
    simp only [Matrix.toLpLin_apply]
    change ((star (J N)) *ᵥ (J N *ᵥ fun j=>cvec N y j)) i=_
    rw [Matrix.mulVec_mulVec,J_star_mul,Matrix.one_mulVec]
  rw [hh,cvec_inner]

def occupiedRange (U : Paper.GaugeField (N*2)) : Submodule ℂ (Euc N) :=
  LinearMap.range (Matrix.toEuclideanLin (occupiedLinked N U))

theorem occupiedRange_invariant (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) (x : Euc N)
    (hx:x∈occupiedRange N U) : antiunitary N x ∈ occupiedRange N U := by
  obtain ⟨v,rfl⟩:=hx
  refine ⟨antiunitary N v,?_⟩
  unfold antiunitary
  rw [conjugate_matrix_vector]
  ext i
  simp only [Matrix.toLpLin_apply]
  change (occupiedLinked N U *ᵥ (J N *ᵥ fun j=>cvec N v j)) i=
    (J N *ᵥ ((occupiedLinked N U).map star *ᵥ fun j=>cvec N v j)) i
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,actual_occupied_quaternionic N β hc U hw]

/-- The real occupied paired basis needed by the original physical
pointwise identity exists on every admitted actual linked gauge fiber. -/
theorem actual_occupied_paired_basis (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0) :
    ∃ L : List (Euc N × Euc N), GoodPairs (antiunitary N) (occupiedRange N U) L :=
  quaternionic_basis_exists (antiunitary N) (antiunitary_square N) (antiunitary_neg N) (antiunitary_inner N)
    (occupiedRange N U) (occupiedRange_invariant N β hc U hw)
end
end Step17Source.Occupied.Native
#print axioms Step17Source.Occupied.Native.J_real
#print axioms Step17Source.Occupied.Native.J_transpose
#print axioms Step17Source.Occupied.Native.J_square
#print axioms Step17Source.Occupied.Native.occupied_projection
#print axioms Step17Source.Occupied.Native.ownerPi_split
#print axioms Step17Source.Occupied.Native.ownerPi_quaternionic
#print axioms Step17Source.Occupied.Native.actual_occupied_quaternionic
#print axioms Step17Source.Occupied.Native.antiunitary_square
#print axioms Step17Source.Occupied.Native.antiunitary_inner
#print axioms Step17Source.Occupied.Native.actual_occupied_paired_basis
