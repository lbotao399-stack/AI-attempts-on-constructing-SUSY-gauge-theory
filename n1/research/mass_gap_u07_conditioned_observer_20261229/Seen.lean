import PairObserver.MassShift
import PairObserver.Angle

/-! The original normalized output controls every small constrained energy plane. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.MovingObserver
variable {k : ℕ} {B : Fine n →ₗ[ℂ] Fine k}
variable {h ε t q : ℝ}

def yieldFactor (h ε t q : ℝ) := (1-2*ε)*h^2 - 2*(t^2*q)

def sees (B : Fine n →ₗ[ℂ] Fine k) (a b : ℝ) (x : Fine n) :=
  a * ‖x‖^2 ≤ b * ‖normalized B x‖^2

variable (he : 0 ≤ ε) (hh : 0 ≤ h)
    (hl : ∀ x, low U (h^2) x = x → (1-ε)*‖x‖^2 ≤ ‖normalized B x‖^2)

include ha he hh hl in
theorem Catalog.sees_graph (I : Finset L) (hi : 0 < p I) (hc : C.price I ≤ t)
    (x : Fine n) (hg : graphLow C (overlap U) (massive U m) I q x) :
    sees B (yieldFactor h ε t q) (h^2) x :=
  seen_norm he hh hl x (C.real_energy ha I hi hc x hg)

include ha he hh hl in
theorem Catalog.sees_compressed (I : Finset L) (hi : 0 < p I) (hc : C.price I ≤ t)
    (x : Fine n) (hg : kineticLow C I q x) :
    sees B (yieldFactor h ε t (m^2+q)) (h^2) x :=
  C.sees_graph ha he hh hl I hi hc x ((shift_low ha C I).mp hg)

omit [NeZero n] in
theorem sees.nonzero {x : Fine n} {a b : ℝ}
    (g : sees B a b x) (hp : 0 < a) (hx : x ≠ 0) : normalized B x ≠ 0 := by
  intro hz
  rw [sees,hz,norm_zero,zero_pow (by decide : 2 ≠ 0), mul_zero] at g
  have h0 := norm_pos_iff.mpr hx
  exact not_lt_of_ge g (by positivity)

include ha in
theorem Catalog.hidden_compressed
    (hg : ∀ v, normalized B v = 0 → (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac U v‖^2)
    (I : Finset L) (hi : 0 < p I) (hc : C.price I ≤ t)
    {x z : Fine n} (hx : normalized B x = 0) (hu : compressed (overlap U) (C.U I) x z) :
    ((1-ε)*h^2 - t^2*m^2) * ‖x‖^2 ≤ t^2 * ‖z‖^2 := by
  have h1 := (hg x hx).trans (compressed_bound ha C I hi hc hu)
  linarith only [h1]

#print axioms PairObserver.yieldFactor
#print axioms PairObserver.sees
#print axioms PairObserver.Catalog.sees_graph
#print axioms PairObserver.Catalog.sees_compressed
#print axioms PairObserver.sees.nonzero
#print axioms PairObserver.Catalog.hidden_compressed

end PairObserver
end
