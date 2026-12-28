import RadialLists

/-!
# Centered lifts, nearest neighbors and the exact support of a local frame
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector opposite stepVector_opposite opposite_opposite axisBlocks)
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeInverseSum (liftFreq radius)
open XuGap.MagneticSpin947 (Spin)
variable {n : ℕ} [NeZero n] {A : Config n} {δ D : ℝ}

def siteRadius (y : FlatSite n) : ℝ := ActualNativeInverseSum.radius (liftFreq y)

omit [NeZero n] in
theorem siteRadius_nonneg (y : FlatSite n) : 0 ≤ siteRadius y := Nat.cast_nonneg _

omit [NeZero n] in
theorem siteRadius_zero (n : ℕ) : siteRadius (0 : FlatSite n) = 0 := by
  simp [siteRadius,liftFreq,ActualNativeInverseSum.radius]

theorem step_component (s : Step) (i : Fin 4) : (stepVector s i).natAbs ≤ 1 := by
  simp only [stepVector]
  split_ifs <;> decide

theorem radius_component (z : Index) (i : Fin 4) : (z i).natAbs ≤ ActualNativeInverseSum.radius z :=
  le_sup (f:=fun j => (z j).natAbs) (mem_univ i)

omit [NeZero n] in
theorem lift_length (y : FlatSite n) : indexLength (liftFreq y) ≤ 4*siteRadius y := by
  have a (i) : |(liftFreq y i:ℝ)| ≤ siteRadius y := by
    unfold siteRadius
    simpa only [Int.cast_natAbs,Int.cast_abs] using
      (Nat.cast_le (α:=ℝ)).mpr (radius_component (liftFreq y) i)
  exact (sum_le_sum (s:=univ) (fun i _ => a i)).trans_eq (by simp)

theorem radius_step (hn : 8 ≤ n) (y : FlatSite n) (s : Step) :
    siteRadius (torusShift n y (stepVector s)) ≤ siteRadius y + 1 := by
  have h : ActualNativeInverseSum.radius (liftFreq (torusShift n y (stepVector s))) ≤ ActualNativeInverseSum.radius (liftFreq y)+1 := by
    rw [ActualNativeInverseSum.radius,Finset.sup_le_iff]
    intro i _
    have a : (((stepVector s i:ℤ):ZMod n).valMinAbs).natAbs ≤ 1 := by
      have e := step_component s i
      rw [(ZMod.valMinAbs_spec _ (stepVector s i)).mpr ⟨rfl,by rw [Set.mem_Ioc]; omega⟩]
      exact e
    exact (ZMod.natAbs_valMinAbs_add_le (y i) (stepVector s i)).trans
      ((Int.natAbs_add_le _ _).trans (Nat.add_le_add (radius_component (liftFreq y) i) a))
  unfold siteRadius
  exact_mod_cast h

theorem lift_interior (y : FlatSite n) (s : Step) (hn : 8 ≤ n)
    (b : 4*siteRadius y < n) :
    liftFreq (torusShift n y (stepVector s)) = liftFreq y+stepVector s := by
  have r : 4*ActualNativeInverseSum.radius (liftFreq y) < n := by unfold siteRadius at b; exact_mod_cast b
  funext i
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by simp [liftFreq,torusShift],?_⟩
  have a := radius_component (liftFreq y) i
  have c := step_component s i
  rw [Pi.add_apply,Set.mem_Ioc]
  omega

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.siteRadius_nonneg
#print axioms XuGap.MagneticGrid.siteRadius_zero
#print axioms XuGap.MagneticGrid.step_component
#print axioms XuGap.MagneticGrid.radius_component
#print axioms XuGap.MagneticGrid.lift_length
#print axioms XuGap.MagneticGrid.radius_step
#print axioms XuGap.MagneticGrid.lift_interior
