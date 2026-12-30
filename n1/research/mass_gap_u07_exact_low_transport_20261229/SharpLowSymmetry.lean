import XuGap.SharpLowEquivariant
import XuGap.SharpLowIntertwine
import XuGap.SharpLowObservation

/-!
# Transport between two fine frames without a choice of basis

The output labels, dimensions and positive singular values can change.
Only the identification of the two nullspaces enters the argument.
-/

noncomputable section
open LinearMap XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n m : ℕ} [NeZero n] [NeZero m] {Y Y' : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y']
    {U : Config n} {V : Config m} {B : Fine n →ₗ[ℂ] Y} {C : Fine m →ₗ[ℂ] Y'}
    (S : Fine n ≃+ Fine m) (hn : ∀ x, ‖S x‖ = ‖x‖)
    (hr : ∀ (t : ℝ) x, S ((t:ℂ) • x) = (t:ℂ) • S x)
    (hd : ∀ x, S (kinetic U x) = kinetic V (S x))
    (hk : ∀ x, B x = 0 ↔ C (S x) = 0) (q : ℝ) {c : ℝ}

omit [NeZero n] [NeZero m] in
include hn hk in
theorem retained_transport (x : Fine n) :
    S (retainedSpace B x) = retainedSpace C (S x) := by
  apply frame_initial S hn (retained_orthogonal B) (retained_orthogonal C) _ x
  intro v
  rw [retained_null,retained_null,hk]

include hr hd in
theorem bottom_transport (x : Fine n) :
    S (bottom q U x) = bottom q V (S x) :=
  intertwine S hr (basis U) (energy U) (basis V) (energy V) (kinetic_symm U)
    (native_eigen U) (kinetic_symm V) (native_eigen V) hd
      (fun t => if t ≤ q then 1 else 0) x

include hn hr hd hk

theorem visible_transport (hc : 0 ≤ c) : Visible U B q c ↔ Visible V C q c := by
  have hw (x : Fine n) :
      S (correction (retainedSpace B) (bottom q U) x) =
        correction (retainedSpace C) (bottom q V) (S x) := by
    rw [correction_apply,frame_hidden S (retained_transport S hn hk),
      bottom_transport S hr hd q,correction_apply]
  rw [Visible,Visible,angle_op _ _ _ _ hc,angle_op _ _ _ _ hc]
  exact iff_of_eq (congrArg (· ≤ c) (norm_transport S hn hw))

theorem reconstruct_transport (hc : 0 < c) (hc' : c < 1) (x : Fine n) :
    S (reconstruct U B q hc hc' x) = reconstruct V C q hc hc' (S x) :=
  solve_transport S hn hr (retained_transport S hn hk) (bottom_transport S hr hd q) hc hc' x

#print axioms XuGap.SharpLow.retained_transport
#print axioms XuGap.SharpLow.bottom_transport
#print axioms XuGap.SharpLow.visible_transport
#print axioms XuGap.SharpLow.reconstruct_transport

end XuGap.SharpLow
