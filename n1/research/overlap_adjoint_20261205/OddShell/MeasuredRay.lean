import OddShell.BoostLifts
import XuGap.NativeOriginalB7TensorRay947

/-! Adapt the B7 stabilizer and tensor ray of NativeOriginalB7TensorRay947 using equality on fields only. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} (Y : SpecialTensor R)
    (p₀ : ∀ i j, C.HasParity false (F.J i j))
variable {u : WeylPair} (hu : spinRay u 0 = 1)
variable {E₁ E₂ I : Type}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    {Δ : AngularExpansion UnitSphere₃ E₁ E₂} {P₀ : Separated I V}
    {S : DottedSpin V WeylPair} {K : UnitGradient Δ S P₀ (H →L[ℂ] H)}
    {L : FinitePart} {one : V} {v : ℂ}
    (a : CommonCollision (nativeOriginalOldSpinMultiplet Y p₀) K L one v)
variable (p : (nativeOriginalOldSpinMultiplet Y p₀).tensorFields)
variable (r : RestAxes B u) (P : PointParity R) (h : R.Weights)
variable {B₀ : TensorBasis V} (D : TensorLaw P B₀)
    (hCent : R.act B.central = P.sign)
variable (m : AngularMotion Δ K.N (conj u) (F.nullD u) (F.rightHook.q (oppositeColumn u)))

def measured_stabilizer
    (st : AngularStabilizer m (r.pointBoost P h) K.w) :
    AngularStabilizer (nativeOriginalB7AngularMotion Y p₀ hu m)
      ((nativeOriginalOldSpinMultiplet Y p₀).pointBoost hu
        ((nativeOriginalOldSpinMultiplet Y p₀).rotation_slot hu) p) K.w where
  parity b k := by
    change R.act B.central (m.M.field b k) = _
    rw [hCent]
    exact st.parity b k
  boost t := by
    obtain ⟨T,Q,Q',e,e',w,k⟩ := st.boost t
    refine ⟨T,Q,Q',e,e',w,fun b j => ?_⟩
    change R.act (B.labBoost hu t) (m.M.field b j) = _
    rw [lab_action_agrees D hu r t]
    exact k b j

variable {E W I' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    {T : RotationTests E} {φ : E →ₗ[ℂ] V →ₗ[ℂ] W}
    {x : Spatial} {s : V}

def measured_tensor_ray
    (shell : RotationShell ((nativeOriginalOldSpinMultiplet Y p₀).rotationFields hu) T φ I')
    (cartan : (nativeOriginalOldSpinMultiplet Y p₀).cartan shell)
    (mean : MeanWard F u a.Φ)
    (same : a.U.word (conj u) = mean.U)
    (st : AngularStabilizer m (r.pointBoost P h) K.w)
    (shared : C.sharedRay mean.U m.U (Δ.ev K.w) x s u)
    (M : WilsonWord (H →L[ℂ] H)) (n : ℕ)
    (radial : WilsonAlong J n M (Y.logPrimitive u x s)) :
    TensorCollisionRay a hu p x s E W I' where
  T := T
  φ := φ
  shell := shell
  cartan := cartan
  descent := nativeOriginalB7MeanDescent Y p₀ hu a mean (by rw [same]; intro i; rfl)
  angular := nativeOriginalB7AngularMotion Y p₀ hu m
  stabilizer := measured_stabilizer Y p₀ hu p r P h D hCent m st
  shared := by
    change C.sharedRay (a.U.word (conj u)) m.U (Δ.ev K.w) x s u
    rw [same]
    exact shared
  M := M
  m := n
  expansion := by
    rw [nativeOriginalOldRadialWord Y u x s]
    exact radial

#print axioms XuGap.NativeSchwartz.measured_stabilizer
#print axioms XuGap.NativeSchwartz.measured_tensor_ray
end XuGap.NativeSchwartz
