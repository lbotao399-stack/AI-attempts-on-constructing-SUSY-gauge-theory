import SignedPressureAmount

/-!
# Finite differences on two positive segments with unrelated eigenframes
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}


variable [Fintype I] [DecidableEq I] {X Y : Matrix I I ℂ} {t : ℝ}

theorem ray_apply_left (hu : IsUnit (gramSegment t X)) :
    gramSegment t X * rayOperator X t = X-1 := by
  have he : gramSegment t X * (X-1) = (X-1) * gramSegment t X := by
    rw [gramSegment_eq,Matrix.add_mul,Matrix.mul_add,one_mul,mul_one,
      Matrix.smul_mul,Matrix.mul_smul]
  rw [rayOperator,←Matrix.mul_assoc,he,Matrix.mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]

theorem ray_apply_right (hu : IsUnit (gramSegment t X)) :
    rayOperator X t * gramSegment t X = X-1 := by
  rw [rayOperator,Matrix.mul_assoc,Ring.inverse_mul_cancel _ hu,mul_one]

theorem ray_sub (hx : IsUnit (gramSegment t X)) (hy : IsUnit (gramSegment t Y)) :
    rayOperator X t - rayOperator Y t =
      Ring.inverse (gramSegment t X) * (X-Y) * Ring.inverse (gramSegment t Y) := by
  apply hx.mul_left_cancel
  apply hy.mul_right_cancel
  rw [Matrix.mul_sub,ray_apply_left hx,Matrix.sub_mul,Matrix.mul_assoc _ (rayOperator Y t),
    ray_apply_right hy,←Matrix.mul_assoc (gramSegment t X) (_ * _) _,
    ←Matrix.mul_assoc (gramSegment t X) _ _,Ring.mul_inverse_cancel _ hx,one_mul,
    Matrix.mul_assoc,Ring.inverse_mul_cancel _ hy,mul_one,gramSegment_eq,gramSegment_eq,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one]
  abel

theorem gramLog_sub (hx : X.PosSemidef) (hy : Y.PosSemidef) (hux : IsUnit X) (huy : IsUnit Y) :
    gramLog X - gramLog Y =
      Matrix.of fun i j => ∫ t in (0:ℝ)..1, (rayOperator X t - rayOperator Y t) i j := by
  ext i j
  simp only [gramLog,Matrix.of_apply,Matrix.sub_apply]
  exact (intervalIntegral.integral_sub
    ((ray_entry_cont hx hux i j).intervalIntegrable_of_Icc zero_le_one)
    ((ray_entry_cont hy huy i j).intervalIntegrable_of_Icc zero_le_one)).symm

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.ray_apply_left
#print axioms XuGap.MagneticGrid.SignedCell.ray_apply_right
#print axioms XuGap.MagneticGrid.SignedCell.ray_sub
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_sub

/-!
# Marked row and column weights with both legs paid
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}


def legWeight (u : I → ℝ) (v : J → ℝ) (i : I) (j : J) := u i * v j

structure Legs (w : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) : Prop where
  edge : ∀ i j, 0 ≤ w i j
  left : ∀ i, 0 ≤ u i
  right : ∀ j, 0 ≤ v j
  forward : ∀ i j, u i ≤ w i j * v j
  back : ∀ i j, v j ≤ u i * w i j

variable [Fintype I] [Fintype J] [Fintype K] {C D : ℝ}
variable {u : I → ℝ} {v : J → ℝ} {s : K → ℝ}
variable {X : Matrix I J ℂ} {Y : Matrix J K ℂ}

omit [Fintype I] [Fintype J] in
theorem legWeight_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (i : I) (j : J) :
    0 ≤ legWeight u v i j := mul_nonneg (hu i) (hv j)

theorem Both.legWeight_left {w : I → J → ℝ} (h : Both w X C) (k : Both (legWeight v s) Y D)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hleg : Legs w u v) (hs : ∀ j, 0 ≤ s j) :
    Both (legWeight u s) (X*Y) (C*D) :=
  h.mul k hc hd hleg.edge (legWeight_nonneg hleg.right hs) (legWeight_nonneg hleg.left hs)
    (fun i j l => (mul_le_mul_of_nonneg_right (hleg.forward i j) (hs l)).trans_eq
      (mul_assoc _ _ _))

theorem Both.legWeight_right {w : J → K → ℝ} (h : Both (legWeight u v) X C) (k : Both w Y D)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hleg : Legs w v s) (hu : ∀ i, 0 ≤ u i) :
    Both (legWeight u s) (X*Y) (C*D) :=
  h.mul k hc hd (legWeight_nonneg hu hleg.left) hleg.edge (legWeight_nonneg hu hleg.right)
    (fun i j l => (mul_le_mul_of_nonneg_left (hleg.back j l) (hu i)).trans_eq
      (mul_assoc _ _ _).symm)

theorem Both.legWeight_star (h : Both (legWeight u v) X C) : Both (legWeight v u) Xᴴ C := by
  have e (i : I) (j : J) : legWeight v u j i = legWeight u v i j := mul_comm _ _
  constructor
  · intro j
    simpa only [e,Matrix.conjTranspose_apply,norm_star] using h.2 j
  · intro i
    simpa only [e,Matrix.conjTranspose_apply,norm_star] using h.1 i

theorem Both.single_cost {w : I → J → ℝ} (h : Both w X C) (hw : ∀ i j, 0 ≤ w i j)
    (i : I) (j : J) : w i j * ‖X i j‖ ≤ C :=
  (Finset.single_le_sum (f:=fun j => w i j * ‖X i j‖)
    (fun k _ => mul_nonneg (hw i k) (norm_nonneg _)) (Finset.mem_univ j)).trans (h.1 i)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.legWeight
#print axioms XuGap.MagneticGrid.SignedCell.Legs
#print axioms XuGap.MagneticGrid.SignedCell.legWeight_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.Both.legWeight_left
#print axioms XuGap.MagneticGrid.SignedCell.Both.legWeight_right
#print axioms XuGap.MagneticGrid.SignedCell.Both.legWeight_star
#print axioms XuGap.MagneticGrid.SignedCell.Both.single_cost

/-!
# Noncommuting products with one marked factor
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}


variable [Fintype I] [Fintype J] [Fintype K] {C D E R : ℝ}
variable {u : I → ℝ} {v : J → ℝ} {s : K → ℝ}
variable {w : I → J → ℝ} {z : J → K → ℝ}
variable {X X' : Matrix I J ℂ} {Y Y' : Matrix J K ℂ}

theorem Both.change_mul (hx : Both w X C) (hy : Both z Y' D)
    (dx : Both (legWeight u v) (X-X') E) (dy : Both (legWeight v s) (Y-Y') R)
    (hl : Legs w u v) (hr : Legs z v s)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E) (hR : 0 ≤ R) :
    Both (legWeight u s) (X*Y-X'*Y') (C*R+E*D) := by
  rw [show X*Y-X'*Y'=X*(Y-Y')+(X-X')*Y' by rw [Matrix.mul_sub,Matrix.sub_mul]; abel]
  exact (hx.legWeight_left dy hc hR hl hr.right).add
    (dx.legWeight_right hy he hd hr hl.left) (legWeight_nonneg hl.left hr.right)

theorem Both.change_star (dx : Both (legWeight u v) (X-X') C) :
    Both (legWeight v u) (Xᴴ-X'ᴴ) C := by
  rw [← Matrix.conjTranspose_sub]
  exact dx.legWeight_star

theorem Both.zero_change (X : Matrix I J ℂ) (w : I → J → ℝ) :
    Both w (X-X) 0 := by simp [Both]

theorem Both.change_diag [DecidableEq I] {w : I → I → ℝ} {A B : Matrix I I ℂ}
    (h : Both w (A-B) C) : Both w ((A+1)-(B+1)) C := by
  simpa only [add_sub_add_right_eq_sub] using h

theorem Both.diff (hx : Both w X C) (hy : Both w X' D) (hw : ∀ i j, 0 ≤ w i j) :
    Both w (X-X') (C+D) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg hw

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Both.change_mul
#print axioms XuGap.MagneticGrid.SignedCell.Both.change_star
#print axioms XuGap.MagneticGrid.SignedCell.Both.zero_change
#print axioms XuGap.MagneticGrid.SignedCell.Both.change_diag
#print axioms XuGap.MagneticGrid.SignedCell.Both.diff

/-!
# Two full endpoint legs on the logarithm difference
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}


variable [Fintype I] [DecidableEq I] {X Y : Matrix I I ℂ} {t C D E : ℝ}
variable {u : I → ℝ} {w : I → I → ℝ}

theorem ray_change_bound (hx : IsUnit (gramSegment t X)) (hy : IsUnit (gramSegment t Y))
    (hu : Legs w u u) (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : Both (legWeight u u) (X-Y) C) (hr : Both w (Ring.inverse (gramSegment t X)) D)
    (hs : Both w (Ring.inverse (gramSegment t Y)) E) :
    Both (legWeight u u) (rayOperator X t - rayOperator Y t) (D*C*E) := by
  rw [ray_sub hx hy]
  exact (hr.legWeight_left h hd hc hu hu.left).legWeight_right hs (mul_nonneg hd hc) he hu hu.left

theorem gramLog_change_bound (hx : X.PosSemidef) (hy : Y.PosSemidef)
    (hux : IsUnit X) (huy : IsUnit Y) (hu : Legs w u u)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : Both (legWeight u u) (X-Y) C)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Both w (Ring.inverse (gramSegment t X)) D)
    (hs : ∀ t ∈ Set.Icc (0:ℝ) 1, Both w (Ring.inverse (gramSegment t Y)) E) :
    Both (legWeight u u) (gramLog X - gramLog Y) (D*C*E) := by
  rw [gramLog_sub hx hy hux huy]
  have ha := integrated_both (legWeight u u) (fun t => rayOperator X t - rayOperator Y t)
    (fun _ => D*C*E) (legWeight_nonneg hu.left hu.right)
    (fun i j => (ray_entry_cont hx hux i j).sub (ray_entry_cont hy huy i j))
    continuousOn_const (fun t ht => ray_change_bound (gram_segment_inverse hx hux ht).1
      (gram_segment_inverse hy huy ht).1 hu hc hd he h (hr t ht) (hs t ht))
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using ha

theorem gramLog_diagonal_bound (h : Both (legWeight u u) (gramLog X - gramLog Y) C)
    (hu : ∀ i, 0 < u i) (i : I) :
    |(gramLog X i i).re - (gramLog Y i i).re| ≤ C / (u i * u i) := by
  rw [le_div_iff₀ (mul_pos (hu _) (hu _)),mul_comm,←Complex.sub_re]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (mul_pos (hu i) (hu i)).le).trans
    (h.single_cost (legWeight_nonneg (fun i => (hu i).le) (fun i => (hu i).le)) i i)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.ray_change_bound
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_change_bound
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_diagonal_bound
