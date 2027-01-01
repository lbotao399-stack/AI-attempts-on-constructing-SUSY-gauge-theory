import ActualOldNativeCanonicalWeightedEllBoth432
import ActualOldNativeAllChannelAnchorInject432

/-! Weighted row/column convolution in the actual coarse anchor
metric. This algebraic receiver will be used with exactly the
native copied affine ell and DF, not another coefficient bank. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {P R U C:Type}[PseudoMetricSpace P][Fintype R][Fintype U][Fintype C]

def actualOldNativeWeightedAbs432 {A B:Type}(ρ:ℝ)(a:A→P)(b:B→P)(D:A→B→ℝ)(i:A)(j:B):ℝ:=
  |D i j| *Real.exp (ρ*dist (a i) (b j))

theorem actualOldNativeWeightedComposeEntry432(ρ:ℝ)(hρ:0≤ρ)
    (a:R→P)(b:U→P)(c:C→P)(D:R→U→ℝ)(E:U→C→ℝ)(i:R)(j:C):
    actualOldNativeWeightedAbs432 ρ a c (fun i j=>∑k:U,D i k*E k j) i j≤
      ∑k:U,actualOldNativeWeightedAbs432 ρ a b D i k*actualOldNativeWeightedAbs432 ρ b c E k j:=by
  unfold actualOldNativeWeightedAbs432
  calc
    _≤(∑k:U,|D i k*E k j|)*Real.exp (ρ*dist (a i) (c j)):=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _≤_:=by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have hd:Real.exp (ρ*dist (a i) (c j))≤
          Real.exp (ρ*dist (a i) (b k))*Real.exp (ρ*dist (b k) (c j)):=by
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left (dist_triangle (a i) (b k) (c j)) hρ).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

theorem actualOldNativeWeightedComposeBoth432(ρ:ℝ)(hρ:0≤ρ)
    (a:R→P)(b:U→P)(c:C→P)(D:R→U→ℝ)(E:U→C→ℝ)
    (BD BE:ℝ)(hBD:0≤BD)(hBE:0≤BE)
    (hDr:∀i,∑k:U,actualOldNativeWeightedAbs432 ρ a b D i k≤BD)
    (hDc:∀k,∑i:R,actualOldNativeWeightedAbs432 ρ a b D i k≤BD)
    (hEr:∀k,∑j:C,actualOldNativeWeightedAbs432 ρ b c E k j≤BE)
    (hEc:∀j,∑k:U,actualOldNativeWeightedAbs432 ρ b c E k j≤BE):
    (∀i,∑j:C,actualOldNativeWeightedAbs432 ρ a c (fun i j=>∑k:U,D i k*E k j) i j≤BD*BE)∧
    (∀j,∑i:R,actualOldNativeWeightedAbs432 ρ a c (fun i j=>∑k:U,D i k*E k j) i j≤BD*BE):=by
  have hD0:∀i k,0≤actualOldNativeWeightedAbs432 ρ a b D i k:=fun _ _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hE0:∀k j,0≤actualOldNativeWeightedAbs432 ρ b c E k j:=fun _ _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  constructor
  · intro i
    calc
      _≤∑j:C,∑k:U,actualOldNativeWeightedAbs432 ρ a b D i k*actualOldNativeWeightedAbs432 ρ b c E k j:=
        Finset.sum_le_sum (fun j _=>actualOldNativeWeightedComposeEntry432 ρ hρ a b c D E i j)
      _=∑k:U,actualOldNativeWeightedAbs432 ρ a b D i k*(∑j:C,actualOldNativeWeightedAbs432 ρ b c E k j):=by
        rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
      _≤∑k:U,actualOldNativeWeightedAbs432 ρ a b D i k*BE:=
        Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hEr k) (hD0 _ _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right (hDr i) hBE
  · intro j
    calc
      _≤∑i:R,∑k:U,actualOldNativeWeightedAbs432 ρ a b D i k*actualOldNativeWeightedAbs432 ρ b c E k j:=
        Finset.sum_le_sum (fun i _=>actualOldNativeWeightedComposeEntry432 ρ hρ a b c D E i j)
      _=∑k:U,(∑i:R,actualOldNativeWeightedAbs432 ρ a b D i k)*actualOldNativeWeightedAbs432 ρ b c E k j:=by
        rw [Finset.sum_comm];simp_rw [Finset.sum_mul]
      _≤∑k:U,BD*actualOldNativeWeightedAbs432 ρ b c E k j:=
        Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (hDc k) (hE0 _ _)
      _≤_:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left (hEc j) hBD

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWeightedComposeBoth432
