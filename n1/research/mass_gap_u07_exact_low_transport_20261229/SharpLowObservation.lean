import XuGap.SharpLowSelection
import XuGap.SharpLowEvent
import XuGap.SharpLowBest

/-!
# The sharp map on the actual original input and the normalized output
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {Y Z : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y] [NormedAddCommGroup Z]
    [InnerProductSpace ℂ Z] (U : Config n) (B : Fine n →ₗ[ℂ] Y)
    (q : ℝ) {c : ℝ} (hc : 0 < c) (hc' : c < 1)

def reconstruct := recover hc hc' (retainedSpace B) (bottom q U)

def read (f : Fine n →ₗ[ℂ] Z) := outputRow hc hc' B (bottom q U) f

theorem read_back (f : Fine n →ₗ[ℂ] Z) (v : Fine n) :
    read U B q hc hc' f (normalized B v) = f (reconstruct U B q hc hc' v) :=
  pullback hc hc' B (bottom q U) f v

theorem earlier (g : Y →ₗ[ℂ] Z) (v : Fine n) :
    read U B q hc hc' (g.comp B) (normalized B v) = g (B v) :=
  retained_row hc hc' B (bottom q U) g v

theorem reconstruct_bound (v : Fine n) :
    (1-c^2) * ‖reconstruct U B q hc hc' v‖^2 ≤ ‖normalized B v‖^2 :=
  (norm_budget hc hc' (bottom q U) (retained_orthogonal B) v).trans_eq
    ((normalized_polar B).square v)

theorem reconstruct_kernel (v : Fine n) : reconstruct U B q hc hc' v = 0 ↔ B v = 0 :=
  (same_kernel hc hc' (bottom q U) (retained_orthogonal B) v).trans (retained_null B v)

theorem reconstruct_fixed (v : Fine n) : B (reconstruct U B q hc hc' v) = B v :=
  by
    have he := congrArg B (preserve hc hc' (bottom q U) (retained_orthogonal B) v)
    rw [retainedSpace,original_fix,original_fix] at he
    exact he

theorem reconstruct_twice (v : Fine n) :
    reconstruct U B q hc hc' (reconstruct U B q hc hc' v) = reconstruct U B q hc hc' v :=
  again hc hc' (bottom q U) (retained_orthogonal B) v

variable {U B q} (h : Visible U B q c)
include h

theorem Visible.fixed {v : Fine n} (hv : Low (basis U) (energy U) q v) :
    reconstruct U B q hc hc' v = v :=
  Angle.full hc hc' h hv

theorem Visible.mode {t : ℝ} (ht : t ≤ q) {v : Fine n}
    (hv : kinetic U v = (t : ℂ) • v) : reconstruct U B q hc hc' v = v :=
  h.fixed hc hc' (project_level (kinetic_symm U) (native_eigen U) ht hv)

theorem Visible.evaluation {t : ℝ} (ht : t ≤ q) {v : Fine n}
    (hv : kinetic U v = (t : ℂ) • v) (f : Fine n →ₗ[ℂ] Z) :
    read U B q hc hc' f (normalized B v) = f v := by
  rw [read_back,h.mode hc hc' ht hv]

#print axioms XuGap.SharpLow.reconstruct
#print axioms XuGap.SharpLow.read
#print axioms XuGap.SharpLow.read_back
#print axioms XuGap.SharpLow.earlier
#print axioms XuGap.SharpLow.reconstruct_bound
#print axioms XuGap.SharpLow.reconstruct_kernel
#print axioms XuGap.SharpLow.reconstruct_fixed
#print axioms XuGap.SharpLow.reconstruct_twice
#print axioms XuGap.SharpLow.Visible.fixed
#print axioms XuGap.SharpLow.Visible.mode
#print axioms XuGap.SharpLow.Visible.evaluation

end XuGap.SharpLow
