import GroupedPaths.LiftTable

/-! Both directions of the convolution bound are independent of volume. Color multiplicity enters once, at the remaining exterior index. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
variable {n : ℕ} [NeZero n] {α : ℝ}
variable {Ω : Type} {U : Ω → Config n} {δ : ℝ}
variable {I J K : Type} {X : I → Site n} {Y : J → Site n} {Z : K → Site n}
variable [Fintype I] [Fintype J] [Fintype K]
    {F : LiftTable α X Y} {G : LiftTable α Y Z} {H : LiftTable α X Z}
    {a b : ℝ}

def LiftTable.bounds (F : LiftTable α X Y) (f : LiftKernel α → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ (∀ i, ∑ j, f (F.get i j) ≤ a) ∧ (∀ j, ∑ i, f (F.get i j) ≤ a)

theorem LiftTable.both {A : Paths Ω α (I × Fin 3) (J × Fin 3)}
    (f : I → J → ℝ) (p : ∀ i j, A.price i j = f i.1 j.1)
    (r : ∀ i, ∑ j, f i j ≤ a) (c : ∀ j, ∑ i, f i j ≤ a) :
    A.both (3*a) := by
  constructor
  · intro i
    simp only [Paths.row, Fintype.sum_prod_type, p, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (r i.1) (by norm_num)
  · intro j
    simp only [Paths.row, Paths.transpose_price, Matrix.transpose_apply,
      Fintype.sum_prod_type, p, Finset.sum_const, Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (c j.1) (by norm_num)

theorem LiftTable.lines_both (p : F.bounds LiftKernel.cost a) :
    (F.lines U).both (3*a) :=
  LiftTable.both (fun i j => (F.get i j).cost) (F.line_price) p.2.1 p.2.2

theorem LiftTable.both_product (h : WeakChart U δ)
    (p : F.bounds LiftKernel.first a) (q : G.bounds LiftKernel.first b) :
    (F.error G h).both (6*δ*a*b) := by
  rw [show 6*δ*a*b = 3*(2*δ*(a*b)) by ring]
  apply LiftTable.both (fun i k => 2*δ*∑ j, (F.get i j).first*(G.get j k).first)
    (F.error_price G h)
  · intro i
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) h.nn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.2.1 i) q.1)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (q.2.1 j) (F.get i j).first_nn
  · intro k
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) h.nn)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.2.2 k) p.1)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (p.2.2 j) (G.get j k).first_nn

theorem LiftTable.product.defect (e : F.product G H) (ha : 0 ≤ α) (h : WeakChart U δ)
    (p : F.bounds LiftKernel.first a) (q : G.bounds LiftKernel.first b) :
    Admits α (fun u => (F.lines U).read u * (G.lines U).read u - (H.lines U).read u)
      (6*δ*a*b) := ⟨F.error G h, LiftTable.both_product h p q, e.read ha h⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.LiftTable.bounds
#print axioms XuGap.GroupedPaths.LiftTable.both
#print axioms XuGap.GroupedPaths.LiftTable.lines_both
#print axioms XuGap.GroupedPaths.LiftTable.both_product
#print axioms XuGap.GroupedPaths.LiftTable.product.defect
