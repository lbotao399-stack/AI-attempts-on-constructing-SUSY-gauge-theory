import FreeAngleSolution

/-!
# Euclidean norm on the alias fibers and the two directions of the column
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

variable {J : Type} [Fintype J]

def fiberVec (v : J → Spin) : PiLp 2 (fun _ : J => Spin) := v
def fiberNorm (v : J → Spin) := ‖fiberVec v‖

theorem fiber_sq (v : J → Spin) : fiberNorm v ^ 2 = ∑ j, ‖v j‖^2 :=
  PiLp.norm_sq_eq_of_L2 _ (fiberVec v)

theorem fiber_nonneg (v : J → Spin) : 0 ≤ fiberNorm v := norm_nonneg _

theorem fiber_one (v : J → Spin) (j : J) : ‖v j‖ ≤ fiberNorm v :=
  PiLp.norm_apply_le (fiberVec v) j

theorem fiber_add (u v : J → Spin) :
    fiberNorm (fun j => u j + v j) ≤ fiberNorm u + fiberNorm v :=
  norm_add_le (fiberVec u) (fiberVec v)

theorem fiber_sub (u v : J → Spin) :
    fiberNorm (fun j => u j - v j) ≤ fiberNorm u + fiberNorm v :=
  norm_sub_le (fiberVec u) (fiberVec v)

theorem fiber_bound {C : ℝ} (hc : 0 ≤ C) (u v : J → Spin)
    (h : ∀ j, ‖u j‖ ≤ C * ‖v j‖) : fiberNorm u ≤ C * fiberNorm v := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (fiber_nonneg _))
  rw [fiber_sq,mul_pow,fiber_sq,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j) _

theorem fiber_single [DecidableEq J] (o : J) (v : Spin) :
    fiberNorm (fun j => if j=o then v else 0) = ‖v‖ := by
  apply (sq_eq_sq₀ (fiber_nonneg _) (norm_nonneg _)).mp
  rw [fiber_sq,Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun j _ hj => by simp [hj])]
  simp

theorem fiber_collect (t : J → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (ht : ∑ j, ‖t j‖^2 ≤ C^2) (u : J → Spin) :
    ‖collect t u‖ ≤ C * fiberNorm u := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (fiber_nonneg _))
  have he : ‖collect t u‖ ≤ ∑ j, ‖t j‖ * ‖u j‖ := by
    simpa only [norm_smul] using norm_sum_le Finset.univ (fun j => t j • u j)
  rw [mul_pow,fiber_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖t j‖) (fun j => ‖u j‖)).trans
      (mul_le_mul_of_nonneg_right ht (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

theorem fiber_column (t : J → ℂ) {C : ℝ} (hc : 0 ≤ C)
    (ht : ∑ j, ‖t j‖^2 ≤ C^2) (v : Spin) :
    fiberNorm (fun j => t j • v) ≤ C * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [fiber_sq,mul_pow]
  simp only [norm_smul,mul_pow,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

theorem fiber_close [DecidableEq J] (o : J) (t : J → ℂ) (g : Spin) (z : J → Spin) :
    fiberNorm (closeRow o t g z) ≤ fiberNorm z + ‖(t o)⁻¹‖ * (‖g‖ + ‖collect t z‖) := by
  unfold closeRow
  refine (fiber_add z (fun j => if j=o then (t o)⁻¹ • (g-collect t z) else 0)).trans ?_
  rw [fiber_single,norm_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))

theorem fiber_off (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    (h : Digit (oddSide l) → Spin) :
    fiberNorm (offMode l k p h) ≤ slopePrice * oddSide l * fiberNorm h := by
  apply fiber_bound (mul_nonneg slopePrice_pos.le (by positivity))
  intro j
  rw [offMode]
  split
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg slopePrice_pos.le (by positivity)) (norm_nonneg _)
  · rename_i hj
    exact mode_bound _ _ _ hp hj _

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.fiberVec
#print axioms XuGap.MagneticGrid.SignedCell.fiberNorm
#print axioms XuGap.MagneticGrid.SignedCell.fiber_sq
#print axioms XuGap.MagneticGrid.SignedCell.fiber_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.fiber_one
#print axioms XuGap.MagneticGrid.SignedCell.fiber_add
#print axioms XuGap.MagneticGrid.SignedCell.fiber_sub
#print axioms XuGap.MagneticGrid.SignedCell.fiber_bound
#print axioms XuGap.MagneticGrid.SignedCell.fiber_single
#print axioms XuGap.MagneticGrid.SignedCell.fiber_collect
#print axioms XuGap.MagneticGrid.SignedCell.fiber_column
#print axioms XuGap.MagneticGrid.SignedCell.fiber_close
#print axioms XuGap.MagneticGrid.SignedCell.fiber_off

/-!
# Uniform real constants for the two powers of the square root of the width
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

def aliasPrice := 16*axisSum^2
def principalPrice : ℝ := 2^16
def columnPrice (D : ℝ) := 1 + aliasPrice*D
def offPrice (D : ℝ) := slopePrice * columnPrice D
def vacantPrice := principalPrice + 1 + aliasPrice * offPrice principalPrice
def inverseConstant := columnPrice vacantPrice + offPrice vacantPrice +
  principalPrice * (1+vacantPrice+aliasPrice*offPrice vacantPrice) + vacantPrice

theorem aliasPrice_nonneg : 0 ≤ aliasPrice := by unfold aliasPrice; positivity
theorem principalPrice_nonneg : 0 ≤ principalPrice := by unfold principalPrice; positivity
theorem columnPrice_nonneg {D : ℝ} (hd : 0 ≤ D) : 0 ≤ columnPrice D :=
  add_nonneg zero_le_one (mul_nonneg aliasPrice_nonneg hd)
theorem offPrice_nonneg {D : ℝ} (hd : 0 ≤ D) : 0 ≤ offPrice D :=
  mul_nonneg slopePrice_pos.le (columnPrice_nonneg hd)
theorem vacantPrice_nonneg : 0 ≤ vacantPrice :=
  add_nonneg (add_nonneg principalPrice_nonneg zero_le_one)
    (mul_nonneg aliasPrice_nonneg (offPrice_nonneg principalPrice_nonneg))
theorem inverseConstant_nonneg : 0 ≤ inverseConstant := by
  have h1 := columnPrice_nonneg vacantPrice_nonneg
  have h2 := offPrice_nonneg vacantPrice_nonneg
  have h3 := principalPrice_nonneg
  have h4 := aliasPrice_nonneg
  have h5 := vacantPrice_nonneg
  unfold inverseConstant
  positivity

variable (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
variable {D N : ℝ}

theorem root_one (l : ℕ) : 1 ≤ Real.sqrt (oddSide l) := by
  have h : 1 ≤ (oddSide l:ℝ) := by exact_mod_cast (show 1 ≤ oddSide l by unfold oddSide; omega)
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h

theorem root_pos (l : ℕ) : 0 < Real.sqrt (oddSide l) := zero_lt_one.trans_le (root_one l)

theorem root_side (l : ℕ) : Real.sqrt (oddSide l) ≤ (oddSide l:ℝ) :=
  (le_mul_of_one_le_left (root_pos l).le (root_one l)).trans_eq (Real.mul_self_sqrt (by positivity))

theorem root_cancel {x : ℝ} (h : x ≤ D * Real.sqrt (oddSide l) * N) :
    aliasPrice / Real.sqrt (oddSide l) * x ≤ aliasPrice * D * N := by
  have hr := root_pos l
  refine (mul_le_mul_of_nonneg_left h (div_nonneg aliasPrice_nonneg hr.le)).trans_eq ?_
  field_simp
  ring

include hp in
theorem bound_column (f : Digit (oddSide l) → Spin) (w : Spin) (hf : fiberNorm f ≤ N)
    (hw : ‖w‖ ≤ D * Real.sqrt (oddSide l) * N) :
    fiberNorm (fun j => f j - coeffMode l p j • w) ≤ columnPrice D * N := by
  have ht : ∑ j, ‖coeffMode l p j‖^2 ≤ (aliasPrice/Real.sqrt (oddSide l))^2 := amplitude_sum _ _ hp
  have h := fiber_column _ (div_nonneg aliasPrice_nonneg (root_pos l).le) ht w
  refine (fiber_sub f (fun j => coeffMode l p j • w)).trans
    ((add_le_add hf (h.trans (root_cancel l hw))).trans_eq ?_)
  rw [columnPrice,add_mul,one_mul]

theorem bound_off (k : ℕ) (f : Digit (oddSide l) → Spin)
    (hf : fiberNorm f ≤ columnPrice D * N) (hc : ∀ i, |p i| ≤ Real.pi) :
    fiberNorm (offMode l k p f) ≤ offPrice D * oddSide l * N := by
  refine (fiber_off l k p hc f).trans
    ((mul_le_mul_of_nonneg_left hf (mul_nonneg slopePrice_pos.le (by positivity))).trans_eq ?_)
  unfold offPrice
  ring

include hp in
theorem bound_collect (z : Digit (oddSide l) → Spin) (hz : fiberNorm z ≤ D * oddSide l * N) :
    ‖collect (coeffMode l p) z‖ ≤ (aliasPrice * D) * Real.sqrt (oddSide l) * N := by
  have ht : ∑ j, ‖coeffMode l p j‖^2 ≤ (aliasPrice/Real.sqrt (oddSide l))^2 := amplitude_sum _ _ hp
  refine (fiber_collect _ (div_nonneg aliasPrice_nonneg (root_pos l).le) ht z).trans ?_
  have h : fiberNorm z ≤ (D*Real.sqrt (oddSide l))*Real.sqrt (oddSide l)*N := by
    rw [mul_assoc D,Real.mul_self_sqrt (by positivity)]
    exact hz
  exact (root_cancel l h).trans_eq (by ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.aliasPrice
#print axioms XuGap.MagneticGrid.SignedCell.principalPrice
#print axioms XuGap.MagneticGrid.SignedCell.columnPrice
#print axioms XuGap.MagneticGrid.SignedCell.offPrice
#print axioms XuGap.MagneticGrid.SignedCell.vacantPrice
#print axioms XuGap.MagneticGrid.SignedCell.inverseConstant
#print axioms XuGap.MagneticGrid.SignedCell.aliasPrice_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.principalPrice_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.columnPrice_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.offPrice_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.vacantPrice_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.inverseConstant_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.root_one
#print axioms XuGap.MagneticGrid.SignedCell.root_pos
#print axioms XuGap.MagneticGrid.SignedCell.root_side
#print axioms XuGap.MagneticGrid.SignedCell.root_cancel
#print axioms XuGap.MagneticGrid.SignedCell.bound_column
#print axioms XuGap.MagneticGrid.SignedCell.bound_off
#print axioms XuGap.MagneticGrid.SignedCell.bound_collect

/-!
# A uniform square-root bound on the recovered coarse component
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

variable (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
variable {N : ℝ}

include hp in
theorem first_bound (f : Digit (oddSide l) → Spin) (hf : fiberNorm f ≤ N) :
    ‖firstSlot l p f‖ ≤ principalPrice * Real.sqrt (oddSide l) * N := by
  rw [firstSlot,norm_smul]
  exact mul_le_mul (amplitude_inverse l p hp) ((fiber_one f _).trans hf) (norm_nonneg _)
    (mul_nonneg principalPrice_nonneg (root_pos l).le)

include hp in
theorem remainder_off (f : Digit (oddSide l) → Spin) :
    (fun j => mode l k p j (remainderRow l p f j)) = offMode l k p (remainderRow l p f) := by
  funext j
  by_cases h : j = central l
  · subst j
    rw [remainder_center l p hp,offMode,if_pos rfl,map_zero]
  · rw [offMode,if_neg h]

include hp in
theorem reading_bound (f : Digit (oddSide l) → Spin) (g : Spin)
    (hf : fiberNorm f ≤ N) (hg : ‖g‖ ≤ N) :
    ‖reading l k p f g‖ ≤ vacantPrice * Real.sqrt (oddSide l) * N := by
  have hN := (fiber_nonneg _).trans hf
  have ha := first_bound l p hp f hf
  have hb : fiberNorm (remainderRow l p f) ≤ columnPrice principalPrice * N :=
    bound_column l p hp f _ hf ha
  have hz := bound_off l p k _ hb hp
  have he := bound_collect l p hp _ hz
  have hn : ‖g‖ ≤ Real.sqrt (oddSide l)*N := hg.trans (le_mul_of_one_le_left hN (root_one l))
  rw [reading,remainder_off l k p hp]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ha hn)) he).trans_eq ?_)
  unfold vacantPrice
  ring

include hp in
theorem recover_bound (u : Digit (oddSide l) → Spin) (w : Spin)
    (h : ∀ j, filled k (aliasPoint l p j) (u j) = u j)
    (hw : vacant (joinHalf l k) p w = w)
    (hf : fiberNorm (pushPlus l p u w) ≤ N) (hg : ‖pushMinus l p u w‖ ≤ N) :
    ‖w‖ ≤ vacantPrice * Real.sqrt (oddSide l) * N := by
  exact (congrArg norm (recovered_vacant l k p hp u w h hw)).symm.le.trans
    ((vacant_bound _ _ _).trans (reading_bound l k p hp _ _ hf hg))

include hp in
theorem recover_plus (u : Digit (oddSide l) → Spin) (w : Spin)
    (hf : fiberNorm (pushPlus l p u w) ≤ N)
    (hw : ‖w‖ ≤ vacantPrice * Real.sqrt (oddSide l) * N) :
    fiberNorm (fun j => posSpin (u j)) ≤ columnPrice vacantPrice * N := by
  have he := bound_column l p hp _ (posSpin w) hf ((pos_bound w).trans hw)
  simpa only [pushPlus,add_sub_cancel_right] using he

include hp in
theorem recover_minus (u : Digit (oddSide l) → Spin) (w : Spin)
    (h : ∀ j, filled k (aliasPoint l p j) (u j) = u j) :
    (fun j => negSpin (u j)) =
      closeRow (central l) (coeffMode l p) (pushMinus l p u w - negSpin w)
        (offMode l k p (fun j => posSpin (u j))) := by
  apply closeRow_unique _ _ (coeff_nonzero l p hp)
  · intro j hj
    simp only [closeRow,offMode,if_neg hj,add_zero]
    exact (filled_graph k (nonprincipal_ne l p hp hj) (u j)).mp (h j)
  · rw [closeRow_collect _ _ (coeff_nonzero l p hp),pushMinus,add_sub_cancel_right]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.first_bound
#print axioms XuGap.MagneticGrid.SignedCell.remainder_off
#print axioms XuGap.MagneticGrid.SignedCell.reading_bound
#print axioms XuGap.MagneticGrid.SignedCell.recover_bound
#print axioms XuGap.MagneticGrid.SignedCell.recover_plus
#print axioms XuGap.MagneticGrid.SignedCell.recover_minus

/-!
# A direct all-width inverse bound on the retained modes
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

variable (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
variable {N : ℝ}

include hp in
theorem minus_bound (u : Digit (oddSide l) → Spin) (w : Spin)
    (h : ∀ j, filled k (aliasPoint l p j) (u j) = u j)
    (hh : fiberNorm (fun j => posSpin (u j)) ≤ columnPrice vacantPrice * N)
    (hw : ‖w‖ ≤ vacantPrice * Real.sqrt (oddSide l) * N)
    (hg : ‖pushMinus l p u w‖ ≤ N) :
    fiberNorm (fun j => negSpin (u j)) ≤
      (offPrice vacantPrice + principalPrice*(1+vacantPrice+aliasPrice*offPrice vacantPrice)) *
        oddSide l * N := by
  have hN := (norm_nonneg _).trans hg
  have hz := bound_off l p k _ hh hp
  have hc := bound_collect l p hp _ hz
  have ht : ‖(coeffMode l p (central l))⁻¹‖ ≤ principalPrice * Real.sqrt (oddSide l) :=
    amplitude_inverse l p hp
  have hs := (norm_sub_le (pushMinus l p u w) (negSpin w)).trans
    (add_le_add (hg.trans (le_mul_of_one_le_left hN (root_one l))) ((neg_bound w).trans hw))
  rw [recover_minus l k p hp u w h]
  refine (fiber_close _ _ _ _).trans ((add_le_add hz (mul_le_mul ht (add_le_add hs hc)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg principalPrice_nonneg (root_pos l).le))).trans_eq ?_)
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (oddSide l))
  linear_combination principalPrice * (1+vacantPrice+aliasPrice*offPrice vacantPrice) * N * hsqrt

theorem fiber_split (u : Digit (oddSide l) → Spin) :
    fiberNorm u ≤ fiberNorm (fun j => posSpin (u j)) + fiberNorm (fun j => negSpin (u j)) := by
  simpa only [pos_neg] using fiber_add (fun j => posSpin (u j)) (fun j => negSpin (u j))

include hp in
theorem mode_inverse_bound (u : Digit (oddSide l) → Spin) (w : Spin)
    (h : ∀ j, filled k (aliasPoint l p j) (u j) = u j)
    (hw : vacant (joinHalf l k) p w = w)
    (hf : fiberNorm (pushPlus l p u w) ≤ N) (hg : ‖pushMinus l p u w‖ ≤ N) :
    fiberNorm u + ‖w‖ ≤ inverseConstant * oddSide l * N := by
  have hN := (norm_nonneg _).trans hg
  have hv := recover_bound l k p hp u w h hw hf hg
  have hh := recover_plus l p hp u w hf hv
  have hm := minus_bound l k p hp u w h hh hv hg
  have hb : ‖w‖ ≤ vacantPrice * oddSide l * N := hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (root_side l) vacantPrice_nonneg) hN)
  have ht : fiberNorm (fun j => posSpin (u j)) ≤ columnPrice vacantPrice * oddSide l * N :=
    hh.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (columnPrice_nonneg vacantPrice_nonneg)
      ((root_one l).trans (root_side l))) hN)
  refine (add_le_add ((fiber_split l u).trans (add_le_add ht hm)) hb).trans_eq ?_
  unfold inverseConstant
  ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.minus_bound
#print axioms XuGap.MagneticGrid.SignedCell.fiber_split
#print axioms XuGap.MagneticGrid.SignedCell.mode_inverse_bound
