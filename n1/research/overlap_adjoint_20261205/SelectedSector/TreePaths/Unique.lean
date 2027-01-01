import TreePaths.Frame

/-! The root-preserving gauge to the tree slice is unique. A field on the slice is fixed, and equivalent representatives with fixed roots give the same reduced field. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
open ActualNativeFaceSelectorBall851 (Index)
open List
variable {i j : Fin 4} {v w : Index} {a : List (Fin 4)} {p q : List Step}
open ActualFiniteSU2OverlapU01
open ActualNativeFaceSelectorBall851 (torusShift)
open ActualStoredFaceSelectorPrice851 (anchor)
open AxialCopies (source center cell root shift)
variable {l m : ℕ} [NeZero l] [NeZero m]
    {x y : Site (l*m)} {z : Site m} (σ : Site m → Equiv.Perm (Fin 4))
open ActualNativeLocalGapRow851 (pathReads stepRead)
variable {e : Link (l*m)} {s : Step}
open PatchGap (gauge)
open TreeSlice (travel)
variable (U : Config (l*m)) {V : Config (l*m)} (odd : l = 2*(l/2)+1)

variable {u : Site (l*m) → SU2}

def fixed (u : Site (l*m) → SU2) := ∀ z, u (root l z) = 1

theorem covariance (u : Site (l*m) → SU2) (x : Site (l*m)) :
    frame σ (gauge u U) x = u (source l m x) * frame σ U x * (u x)⁻¹ :=
  TreeSlice.move u U (endpoint σ x)

theorem pinned (a : ∀ e ∈ edges σ l, U e = 1) (x : Site (l*m)) :
    frame σ U x = 1 :=
  TreeSlice.flat (fun e h => a e ((used σ).mpr ⟨x,h⟩))

theorem unique_frame (f : fixed u) (a : ∀ e ∈ edges σ l, gauge u U e = 1) :
    u = frame σ U := by
  funext x
  have h := (covariance σ U u x).symm.trans (pinned σ _ a x)
  rw [source,f _,one_mul,mul_inv_eq_one] at h
  exact h.symm

def reduced := gauge (frame σ U) U

theorem retract (a : ∀ e ∈ edges σ l, U e = 1) : reduced σ U = U := by
  funext e
  rw [reduced,PatchGap.gauge,pinned σ U a,pinned σ U a]
  simp

theorem invariant (f : fixed u) : reduced σ (gauge u U) = reduced σ U := by
  funext e
  simp only [reduced,PatchGap.gauge,covariance,source,f _,one_mul]
  group

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.fixed
#print axioms XuGap.TreePaths.covariance
#print axioms XuGap.TreePaths.pinned
#print axioms XuGap.TreePaths.unique_frame
#print axioms XuGap.TreePaths.reduced
#print axioms XuGap.TreePaths.retract
#print axioms XuGap.TreePaths.invariant
