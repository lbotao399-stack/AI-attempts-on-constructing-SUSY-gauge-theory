import XuGap.PhysicalGradient
import XuGap.StrongMoments

/-!
# Intermediate-energy matrix elements of the real tensor

Both orders of a bounded commutator use the very same two maps.
The upper endpoint can change independently of the external band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


theorem pair_commutator (A B : H →L[ℂ] H) (u v : H) :
    ⟪u,commutator A A B B v⟫_ℂ =
      Complex.I * (⟪A u,B v⟫_ℂ - conj ⟪A v,B u⟫_ℂ) := by
  simp only [commutator,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply,inner_smul_right,inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

variable (i : TripleIndex → ι) (j : HookIdx) (p : TripleIndex) {a b d r : ℝ}

def ContinuumSector.pointLeg (p : TripleIndex) (b d : ℝ) :=
  X.tensorFamily i p b * S.cut d

def ContinuumSector.highLeg (p : TripleIndex) (a b d : ℝ) :=
  S.slab a b * X.pointLeg i p b d

theorem ContinuumSector.pointLeg_entry (h : d ≤ b) (u v : H) :
    ⟪u,X.pointLeg i p b d v⟫_ℂ =
      (X.fields.form (i p)).read 0 ((S.input b).includeBand u)
        ((S.input d).includeBand v) := by
  rw [pointLeg,ContinuousLinearMap.mul_apply,tensorFamily,originOp,
    physicalPoint_element,S.include_twice h]

theorem ContinuumSector.pointLeg_bounded {M : ℝ} (h : ‖X.tensorFamily i p b‖ ≤ M) (d : ℝ) :
    ‖X.pointLeg i p b d‖ ≤ M := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h
  exact (S.cut_band d).contraction

theorem ContinuumSector.highLeg_bounded {M : ℝ} (_ha : a ≤ b)
    (h : ‖X.tensorFamily i p b‖ ≤ M) (d : ℝ) :
    ‖X.highLeg i p a b d‖ ≤ M :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (S.slab_norm a b)).trans
    (X.pointLeg_bounded i p h d))

def ContinuumSector.legEntry (j : HookIdx) (p : TripleIndex) (b d r : ℝ) (u v : H) :=
  (X.fields.form (i p)).read 0
    ((S.input b).includeBand (X.fields.localCharge i j r ((S.input d).includeBand u)))
    ((S.input d).includeBand v)

theorem ContinuumSector.low_entry (hd : 0 ≤ d) (h : d ≤ b) (hr : 0 < r) (u v : H) :
    ⟪X.boundedCharge i j b d r u,X.pointLeg i p b d v⟫_ℂ =
      X.legEntry i j p b d r u v := by
  rw [X.boundedCharge_apply i j hd h hr,X.pointLeg_entry i p h,S.include_twice le_rfl]
  rfl

omit [CompleteSpace H] in
theorem JointSpectrum.slab_pair (J : JointSpectrum H) (h : a ≤ b) (u v : H) :
    ⟪J.slab a b u,J.slab a b v⟫_ℂ =
      ⟪J.cut b u,v⟫_ℂ - ⟪J.cut a u,v⟫_ℂ := by
  unfold JointSpectrum.slab
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,inner_sub_left]
  rw [← (J.cut_band b).hermitian,← (J.cut_band b).hermitian,
    ← (J.cut_band a).hermitian,← (J.cut_band a).hermitian]
  simp only [← ContinuousLinearMap.mul_apply,J.larger _ _ h,J.nested h,J.nested le_rfl]
  abel

theorem ContinuumSector.high_entry (hd : 0 ≤ d) (h : d ≤ a) (ha : a ≤ b)
    (hr : 0 < r) (u v : H) :
    ⟪X.highCharge i j a b d r u,X.highLeg i p a b d v⟫_ℂ =
      X.legEntry i j p b d r u v - X.legEntry i j p a d r u v := by
  rw [X.highCharge_apply i j hd h ha hr,highLeg,ContinuousLinearMap.mul_apply,
    S.slab_pair ha,X.pointLeg_entry i p (h.trans ha),X.pointLeg_entry i p (h.trans ha),
    S.include_twice le_rfl,S.include_twice ha]
  rfl

#print axioms XuGap.pair_commutator
#print axioms XuGap.ContinuumSector.pointLeg_entry
#print axioms XuGap.ContinuumSector.pointLeg_bounded
#print axioms XuGap.ContinuumSector.highLeg_bounded
#print axioms XuGap.ContinuumSector.low_entry
#print axioms XuGap.JointSpectrum.slab_pair
#print axioms XuGap.ContinuumSector.high_entry

end XuGap
