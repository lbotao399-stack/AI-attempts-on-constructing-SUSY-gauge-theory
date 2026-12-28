import D4Bridge.FixedMatch
import D4Bridge.ReverseSharp

/-! One initial identity per spin direction, independent of the test.
The two refined estimates refer to the even primitive and the even
radial product. A single gradient works around each entire circle. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {x : Spatial} {u z : WeylPair} {f b s : V}
    {χ : CompactTransfer} {R : ℝ} {v : ℂ} {w : Momentum}


def evenProfiles (C : MultipletChart Z F) (x : Spatial) (u : WeylPair) (f b : V)
    (B : ℝ → H →L[ℂ] H) : Prop :=
  ∀ χ : CompactTransfer, (∀ k ∈ tsupport χ.f, ⟪k,spinRay u⟫_ℝ ≠ 0) →
    Z.shell.read χ.test B ∈ fixedRadius H 3 (5/2) ∧ sharpRadial (C.outerM χ x f u b)

def profileCircle (C : MultipletChart Z F) (v : ℂ) (w : Momentum) : Prop :=
  ∃ x : Spatial, x ≠ 0 ∧ spaceVector x = (1/2:ℝ) • w ∧
    ∃ s f : V, SingleParity F false f ∧ C.Centered s f v ∧
    ∃ K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H, ∀ u : WeylPair, spinRay u 0 = 1 →
      ⟪w,spinRay u⟫_ℝ = 0 → ∃ z b, spinRay (conj z) 0 = 1 ∧
        MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b ∧
        Nonempty (LineFrame C x u f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b) ∧
        ∃ h : PhysicalMatch C x s u z K, evenProfiles C x u f b h.B

theorem physical_profile (d : profileCircle C v w) : Nonempty (PhysicalCircle C v w) := by
  obtain ⟨x,hx,hw,s,f,hf,hs,K,a⟩ := d
  refine ⟨⟨x,hx,hw,s,f,hf,hs,K,fun u hu hg => ?_⟩⟩
  obtain ⟨z,b,hz,M,L,h,_⟩ := a u hu hg
  exact ⟨z,b,hz,M,L,⟨h⟩⟩

theorem profile_gradient (A : CapLift Z.action) (d : profileCircle C v w) :
    sharpGradient Z.shell C.primary v w := by
  obtain ⟨x,hx,hw,s,f,hf,hs,K,a⟩ := d
  refine ⟨C.outside hx hf K,fun u hu hg χ k => ?_⟩
  obtain ⟨z,b,hz,M,⟨L⟩,h,r⟩ := a u hu hg
  obtain ⟨R,p⟩ := χ.patch _ k
  obtain ⟨hB,hM⟩ := r χ k
  apply fixed_eq (fixed_match A h hx hz M L p hB hM)
  intro E he _ δ hd _
  exact (C.measured_identity hx hf hs M χ hw he hd
    (K := K) (B := h.B) (Y := J.nullDerivative u h.Y) (h.unit E he)).symm

theorem profile_pair (A : CapLift Z.action) (k : C.realTests)
    (d : ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → profileCircle C v w) :
    (∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 → sharpGradient Z.shell C.primary v w) ∧
      ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
        sharpGradient Z.shell.reflect C.secondary (conj v * Complex.I) w := by
  refine ⟨fun w hw ht => profile_gradient A (d w hw ht),fun w hw ht => ?_⟩
  have a := reverse_sharp k (profile_gradient A (d (pauliFlip w) (by rw [pauliFlip.norm_map,hw])
    (by simp [pauliFlip_axis,ht])))
  rwa [pauliFlip_twice] at a

#print axioms XuGap.NativeSchwartz.evenProfiles
#print axioms XuGap.NativeSchwartz.profileCircle
#print axioms XuGap.NativeSchwartz.physical_profile
#print axioms XuGap.NativeSchwartz.profile_gradient
#print axioms XuGap.NativeSchwartz.profile_pair
end XuGap.NativeSchwartz
