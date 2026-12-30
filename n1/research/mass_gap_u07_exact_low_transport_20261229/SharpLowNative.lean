import XuGap.SharpLowEnergy
import XuGap.SharpLowDeficit
import XuGap.SharpLowRandom
import XuGap.Sprint07ActualOverlap

/-!
# The input is the squared AP overlap on the actual links

The Dirac operator is not assumed to have trivial kernel.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    (U : Config n) (B : Fine n →ₗ[ℂ] Y) (q c : ℝ)

def kinetic := (adjoint (dirac U)).comp (dirac U)

theorem kinetic_symm : (kinetic U).IsSymmetric := by
  intro x y
  rw [kinetic,comp_apply,comp_apply,adjoint_inner_left,adjoint_inner_right]

def Visible : Prop := Angle (basis U) (energy U) q c (retainedSpace B)

variable {q c} (hc : 0 < c) (hc' : c < 1)

def recoverInput (q : ℝ) :=
  recover hc hc' (retainedSpace B) (filter (basis U) (energy U) q)

variable {U B} (hq : 0 < q)

include hq in
theorem Visible.low (h : Visible U B q c) (v : Fine n)
    (hv : Low (basis U) (energy U) (q/4) v) : recoverInput U B hc hc' q v = v :=
  Angle.exact hq hc hc' h v hv

include hq in
theorem Visible.level (h : Visible U B q c) {t : ℝ} (ht : t ≤ q/4)
    (v : Fine n) (hv : kinetic U v = (t : ℂ) • v) : recoverInput U B hc hc' q v = v :=
  Angle.eigen hq hc hc' h (kinetic_symm U) (native_eigen U) ht v hv

include hq in
theorem Visible.gap (h : Visible U B q c) {v : Fine n} (hv : B v = 0) :
    (1 - c^2) * q * ‖v‖^2 ≤ ‖dirac U v‖^2 :=
  Angle.floor (native_eigen U) h hq.le (retained_orthogonal B) ((retained_null B v).mpr hv)

theorem same_observation (U : Config n) (B : Fine n →ₗ[ℂ] Y) (q : ℝ) (v : Fine n) :
    B (recoverInput U B hc hc' q v) = B v := by
  have he : retainedSpace B (recoverInput U B hc hc' q v) = retainedSpace B v :=
    preserve hc hc' _ (retained_orthogonal B) v
  exact (original_fix B _).symm.trans ((congrArg B he).trans (original_fix B _))

variable {Ω : Type*} [MeasurableSpace Ω] (u : Ω → Config n)
    (M : Ω → Fine n →ₗ[ℂ] Y)

theorem measured_recovery (q : ℝ) (hu : Borel (fun ω => dirac (u ω))) (hm : Borel M) :
    Borel (fun ω => recoverInput (u ω) (M ω) hc hc' q) :=
  Borel.full (fun ω => basis (u ω)) (fun ω => energy (u ω)) (fun ω => kinetic_symm (u ω))
    (fun ω => native_eigen (u ω)) hc hc' q hm (hu.adj.comp hu)

#print axioms XuGap.SharpLow.kinetic
#print axioms XuGap.SharpLow.kinetic_symm
#print axioms XuGap.SharpLow.Visible
#print axioms XuGap.SharpLow.recoverInput
#print axioms XuGap.SharpLow.Visible.low
#print axioms XuGap.SharpLow.Visible.level
#print axioms XuGap.SharpLow.Visible.gap
#print axioms XuGap.SharpLow.same_observation
#print axioms XuGap.SharpLow.measured_recovery

end XuGap.SharpLow
