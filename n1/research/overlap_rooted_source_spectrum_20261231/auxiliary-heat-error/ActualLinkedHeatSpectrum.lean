import ActualLinkedQuaternionic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Actual regular linked Wilson H, quaternionic eigenspaces and their
admission gap. No spectral value chosen independently of the gauge. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.Heat
open Matrix Complex
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators ComplexOrder
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open XuGap.ActualU2QuaternionicBasis
open XuGap.ActualFiniteSU2OverlapU01 (Op Slot wilsonH)
variable (N : ℕ+)

def Hlinked (U : Paper.GaugeField (N*2)) : Op N.val :=
  wilsonH (linkedConfig N U)

theorem linked_h_reindex (U : Paper.GaugeField (N*2)) :
    reindexOp N (targetCut N) (Hlinked N U)=
      Paper.hermitianWilson (targetCut N) (Paper.fermionLinks U) :=
  hermitian_equal N (targetCut N) (Paper.fermionLinks U)

theorem linked_h_hermitian (U : Paper.GaugeField (N*2))
    (h : Paper.Regular (Paper.fermionLinks U)) : (Hlinked N U).IsHermitian := by
  change star (Hlinked N U)=Hlinked N U
  apply (reindexOp N (targetCut N)).injective
  rw [reindex_star,linked_h_reindex]
  exact (Paper.step02 _ _ h).1

theorem linked_h_quaternionic (U : Paper.GaugeField (N*2)) :
    Hlinked N U*J N=J N*(Hlinked N U).map star := by
  apply (reindexOp N (targetCut N)).injective
  rw [map_mul,map_mul,reindex_conj,linked_h_reindex,reindex_J]
  unfold Paper.hermitianWilson
  have m : ∀ A B : Paper.FieldOp N, (A*B).map star=A.map star*B.map star :=
    fun A B => (starRingEnd ℂ).mapMatrix.map_mul A B
  rw [m,Paper.spin_conj,Paper.five_conj,mul_assoc,←Paper.wilson_conj,
    ←mul_assoc,←mul_assoc,Paper.spin_mul,Paper.spin_mul,Paper.five_real]

theorem linked_h_margin (U : Paper.GaugeField (N*2))
    (h : Paper.Regular (Paper.fermionLinks U)) :
    (Hlinked N U ^ 2 - (1/2:ℂ) • 1).PosSemidef := by
  have hm := (Paper.step02 (targetCut N) (Paper.fermionLinks U) h).2.2.1
  have he : reindexOp N (targetCut N) (Hlinked N U ^ 2 - (1/2:ℂ) • 1) =
      Paper.hermitianWilson (targetCut N) (Paper.fermionLinks U)^2 -
        (1/2:ℝ) • 1 := by
    rw [map_sub,map_pow,linked_h_reindex,show (1/2:ℂ)=((1/2:ℝ):ℂ) from by norm_num,
      reindex_real_smul,map_one]
  have hh := hm.submatrix (slotEquiv N (targetCut N))
  have he' : (Paper.hermitianWilson (targetCut N) (Paper.fermionLinks U)^2 -
      (1/2:ℝ) • 1).submatrix (slotEquiv N (targetCut N)) (slotEquiv N (targetCut N)) =
      Hlinked N U ^ 2 - (1/2:ℂ) • 1 := by
    rw [←he]
    ext i j
    simp only [Matrix.submatrix_apply,reindex_entry]
  rw [he'] at hh
  exact hh

def linkedEig (U : Paper.GaugeField (N*2)) (lam : ℝ) : Submodule ℂ (Euc N) :=
  Module.End.eigenspace (Matrix.toEuclideanLin (Hlinked N U)) (lam:ℂ)

theorem linked_eigen_antiunitary (U : Paper.GaugeField (N*2)) (lam : ℝ) (x : Euc N)
    (hx : x∈linkedEig N U lam) : antiunitary N x∈linkedEig N U lam := by
  have he : Matrix.toEuclideanLin (Hlinked N U) x=(lam:ℂ)•x :=
    (Module.End.mem_eigenspace_iff.mp hx)
  apply Module.End.mem_eigenspace_iff.mpr
  unfold antiunitary
  have hc := congrArg (cvec N) he
  have hscalar : cvec N ((lam:ℂ)•x)=(lam:ℂ)•cvec N x := by
    ext i; simp [cvec_apply]
  rw [conjugate_matrix_vector,hscalar] at hc
  calc
    Matrix.toEuclideanLin (Hlinked N U) (Matrix.toEuclideanLin (J N) (cvec N x)) =
      Matrix.toEuclideanLin (Hlinked N U*J N) (cvec N x) := by
        ext i
        change ((Hlinked N U)*ᵥ (J N*ᵥ fun j=>cvec N x j)) i=_
        rw [Matrix.mulVec_mulVec]; rfl
    _ = Matrix.toEuclideanLin (J N) (Matrix.toEuclideanLin ((Hlinked N U).map star) (cvec N x)) := by
      rw [linked_h_quaternionic]
      ext i
      change ((J N*((Hlinked N U).map star))*ᵥ fun j=>cvec N x j) i=_
      rw [←Matrix.mulVec_mulVec]; rfl
    _=(lam:ℂ)•Matrix.toEuclideanLin (J N) (cvec N x) := by rw [hc,map_smul]

/-- The existing exact antiunitary basis theorem applies to each actual
linked H eigenspace, not only to its aggregate occupied band. -/
theorem actual_eigenpair_basis (U : Paper.GaugeField (N*2)) (lam : ℝ) :
    ∃ L : List (Euc N×Euc N), GoodPairs (antiunitary N) (linkedEig N U lam) L :=
  quaternionic_basis_exists (antiunitary N) (antiunitary_square N) (antiunitary_neg N)
    (antiunitary_inner N) (linkedEig N U lam) (linked_eigen_antiunitary N U lam)

/-- Every nonzero unit eigenvector of the actual admitted H has
|lambda| >= 1/sqrt(2), and hence a conservative uniform gap 1/2. -/
theorem actual_eigen_gap (U : Paper.GaugeField (N*2))
    (h : Paper.Regular (Paper.fermionLinks U)) (lam : ℝ) (x : Euc N)
    (hx : x∈linkedEig N U lam) (hn : ⟪x,x⟫_ℂ=1) : (1/2:ℝ)≤|lam| := by
  have he : Matrix.toEuclideanLin (Hlinked N U) x=(lam:ℂ)•x :=
    (Module.End.mem_eigenspace_iff.mp hx)
  let v : Slot N.val→ℂ := fun j=>x j
  have hv : Hlinked N U *ᵥ v = (lam:ℂ)•v := by
    funext i
    exact congrArg (fun z:Euc N=>z i) he
  have hn' : star v ⬝ᵥ v=1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hn
    simpa [v,dotProduct,mul_comm] using hn
  have hp := (linked_h_margin N U h).dotProduct_mulVec_nonneg v
  rw [pow_two,Matrix.sub_mulVec,←Matrix.mulVec_mulVec, hv,Matrix.mulVec_smul,hv,
    Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul,←sub_smul,dotProduct_smul,hn',smul_eq_mul,mul_one] at hp
  have hp' := (RCLike.nonneg_iff.mp hp).1
  have hs : (1/2:ℝ)≤lam^2 := by
    simpa [pow_two,Complex.mul_re] using hp'
  nlinarith [sq_abs lam,abs_nonneg lam]

theorem actual_pair_gap (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U≠0)
    (lam : ℝ) (L : List (Euc N×Euc N))
    (hL : GoodPairs (antiunitary N) (linkedEig N U lam) L) (z : Euc N×Euc N) (hz:z∈L) :
    (1/2:ℝ)≤|lam| :=
  actual_eigen_gap N U ((Paper.wilsonFamily N β hc).regular U hw) lam z.1
    (hL.1 z hz).1 (hL.1 z hz).2.2.2.1

#print axioms linked_h_reindex
#print axioms linked_h_hermitian
#print axioms linked_h_quaternionic
#print axioms linked_h_margin
#print axioms actual_eigenpair_basis
#print axioms actual_eigen_gap
#print axioms actual_pair_gap
end Step18Aux.Heat
