import XuGap.WardTwist

/-!
# Matrix variation on a measured polynomial at arbitrary mass
-/

noncomputable section
open Filter Finset
open scoped Matrix BigOperators Topology
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n]

theorem rotate_test (W : Ket (Slot n)) (C b : Op n) (a : Bra (Slot n)) :
    W (twisted (auxiliary n) (spinMatrix (physicalFrame n) C b a)) =
      (∑ e : Slot n × Slot n, (C*b : Op n) e.1 e.2 *
        W (addPair e (twisted (auxiliary n) a))) / 2 := by
  rw [spinMatrix,Frame.rotation,LinearMap.sum_apply,map_sum,map_sum,Finset.sum_div]
  apply sum_congr rfl
  intro e _
  rw [LinearMap.smul_apply,map_smul,twist_second,map_smul,map_neg,smul_eq_mul,
      halfSpin,Matrix.smul_apply,smul_eq_mul,addPair]
  ring

theorem rotate_gaussian (A C b : Op n) (a : Bra (Slot n)) :
    gaussian A (twisted (auxiliary n) (spinMatrix (physicalFrame n) C b a)) =
      differential A (C*b) (twisted (auxiliary n) a) :=
  rotate_test (gaussian A) C b a

theorem change_pair (U : Config n) (b : Op n) (a : Bra (Slot n)) :
    centeredSource U (spinMatrix (physicalFrame n) charge b a) =
      differential (majoranaMatrix U masslessTuning) (charge*b) (twisted (auxiliary n) a) :=
  rotate_gaussian (majoranaMatrix U masslessTuning) charge b a

variable {z β : ℝ} {U : ℝ → Config n} {b : Op n}

theorem majorana_change
    (hd : ∀ i j, HasDerivAt (fun t => overlap (U t) i j) (b i j) z)
    (i j : Slot n) :
    HasDerivAt (fun t => majoranaMatrix (U t) masslessTuning i j) ((charge*b : Op n) i j) z := by
  simp only [majoranaMatrix,massive_zero,Matrix.mul_apply]
  apply HasDerivAt.sum
  intro k _
  exact (hd k j).const_mul _

/-- The full rank-independent response, with the actual lattice Majorana
matrix. The test polynomial stays fixed in this formula. -/
theorem centered_change
    (ha : ∀ᶠ t in 𝓝 z, gaugeDensity β (U t) ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun t => overlap (U t) i j) (b i j) z)
    (a : Bra (Slot n)) :
    HasDerivAt (fun t => centeredSource (U t) a)
      (centeredSource (U z) (spinMatrix (physicalFrame n) charge b a)) z := by
  rw [change_pair]
  exact original_derivative ha (majorana_change hd) (twisted (auxiliary n) a)

/-- The skew condition required by the transport rule follows by
uniqueness of the derivative on the open part of the collar. -/
theorem skew_change
    (ha : ∀ᶠ t in 𝓝 z, gaugeDensity β (U t) ≠ 0)
    (hd : ∀ i j, HasDerivAt (fun t => overlap (U t) i j) (b i j) z) :
    (charge*b : Op n)ᵀ = -(charge*b : Op n) := by
  ext i j
  change (charge*b : Op n) j i = -(charge*b : Op n) i j
  apply (majorana_change hd j i).unique
  apply (majorana_change hd i j).neg.congr_of_eventuallyEq
  filter_upwards [ha] with t ht
  have h := skew_majorana β (U t) masslessTuning ht
  let e := slotOrder n
  simpa only [orderedMatrix,e,Equiv.symm_apply_apply,Pi.neg_apply] using h (e i) (e j)

#print axioms XuGap.Measured.rotate_test
#print axioms XuGap.Measured.rotate_gaussian
#print axioms XuGap.Measured.change_pair
#print axioms XuGap.Measured.majorana_change
#print axioms XuGap.Measured.centered_change
#print axioms XuGap.Measured.skew_change

end XuGap.Measured
