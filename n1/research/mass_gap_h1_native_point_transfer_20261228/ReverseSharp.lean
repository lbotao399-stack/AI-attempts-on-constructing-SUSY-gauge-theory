import D4Bridge.GradientGap
import XuGap.BothCircles
import XuGap.HookAdjoint

/-! The reverse of a Fourier profile includes a change of sign and a
complex conjugation. Both preserve the distance from a forbidden ray. -/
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


open ContinuousLinearMap

theorem reverse_disjoint (χ : CompactTransfer) (y : Momentum)
    (h : ∀ k ∈ tsupport χ.f, ⟪k,y⟫_ℝ ≠ 0) :
    ∀ k ∈ tsupport χ.reverse.f, ⟪k,y⟫_ℝ ≠ 0 := by
  have a : tsupport χ.reverse.f ⊆ Neg.neg ⁻¹' tsupport χ.f := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_neg)
    intro k hk
    apply subset_closure
    change conj (χ.f (-k)) ≠ 0 at hk
    exact fun e => hk (by rw [show χ.f (-k) = 0 from e,map_zero])
  intro k hk
  simpa only [inner_neg_left,neg_ne_zero] using h (-k) (a hk)

theorem reverse_read_norm (Z : ContinuumSector J Λ ι) (χ : CompactTransfer)
    (E δ : ℝ) (X : H →L[ℂ] H) :
    ‖Z.shell.bandRead χ.test E δ (adjoint X)‖ =
      ‖Z.shell.bandRead χ.reverse.test E δ X‖ := by
  have e := Z.shell.adjoint_read χ E δ (fun _ => adjoint X) (fun _ => X)
    (fun x => by rw [Z.shift_adjoint,adjoint_adjoint])
  exact (adjoint.norm_map _).symm.trans (congrArg norm e)

theorem reverse_residual {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}
    (k : C.realTests) {E δ : ℝ} (he : 0 < E) (hd : 0 < δ) :
    ‖shellRead (χ.root (conj v * Complex.I) ((δ*E) • pauliFlip w)).test (δ*E)
          (Z.shell.reflect.orbit C.secondary (conj u) E) -
        Z.shell.reflect.gradient (reverseGradient K) u
          (χ.directional (spinRay (conj u))).test E δ‖ =
    ‖shellRead (χ.reflect.reverse.root v ((δ*E) • w)).test (δ*E)
          (Z.shell.orbit C.primary u E) -
        Z.shell.gradient K (conj u) (χ.reflect.reverse.directional (spinRay u)).test E δ‖ := by
  have h := reverse_read_norm Z χ.reflect E δ
    (v • (Z.shell.orbit C.primary u E ((1/2:ℝ) • w) +
       Z.shell.orbit C.primary u E (-((1/2:ℝ) • w))) -
     J.rayAct u E (K (conj u) E))
  rw [map_sub,map_smulₛₗ,map_add,k.orbit u he.le,k.orbit u he.le,← smul_add,smul_smul,
    Z.ray_adjoint u he.le,map_sub,Z.back_root χ he hd,Z.back_gradient χ he hd,
    map_sub,Z.read_root χ.reflect.reverse he hd,Z.read_gradient χ.reflect.reverse he hd] at h
  exact h

theorem reverse_sharp (k : C.realTests)
    (d : sharpGradient Z.shell C.primary v w) :
    sharpGradient Z.shell.reflect C.secondary (conj v * Complex.I) (pauliFlip w) := by
  obtain ⟨K,h⟩ := d
  refine ⟨reverseGradient K,fun a => ?_⟩
  obtain ⟨u,rfl⟩ : ∃ u, a = conj u := ⟨conj a,by simp⟩
  intro hu hw χ hχ
  rw [starRingEnd_self_apply]
  rw [← pauliFlip_ray,pauliFlip_axis] at hu
  rw [← pauliFlip_ray,pauliFlip.inner_map_map] at hw
  obtain ⟨B,hb,bnd⟩ := h u (by simpa using hu) hw χ.reflect.reverse
    (reverse_disjoint _ _ (χ.flipped_patch u hχ))
  refine ⟨B,hb,fun δ hd hs => ?_⟩
  filter_upwards [small_energy,bnd δ hd hs] with E he r
  rw [reverse_residual k he.1 hd]
  exact r

#print axioms XuGap.NativeSchwartz.reverse_disjoint
#print axioms XuGap.NativeSchwartz.reverse_read_norm
#print axioms XuGap.NativeSchwartz.reverse_residual
#print axioms XuGap.NativeSchwartz.reverse_sharp
end XuGap.NativeSchwartz
