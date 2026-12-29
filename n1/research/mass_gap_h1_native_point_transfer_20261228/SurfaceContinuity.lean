import D4Bridge.DecayingSums
import D4Bridge.CutRepair
import XuGap.SurfaceRemainders

/-! For any angular representation, each of the three original surface errors is stable under exponentially decreasing local perturbations. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {Y : SpecialTensor R} {s : V}
    {O O' : WilsonTable E V}


theorem surface_transfer (surface : SurfaceRemainders Y A O s)
    (hi : O'.integrable)
    (small : ∀ (v w : V) (p : ℂ × E),
      (fun t => O.value v w p t - O'.value v w p t) ∈ decayingSpan V) :
    SurfaceRemainders Y A O' s := by
  have curr (ω : UnitSphere₃) (a b : V) :
      (fun t => O.rayValue A ω a b t - O'.rayValue A ω a b t) ∈ decayingSpan V :=
    decay_add (small b a (1,A.eval ω)) (small a b (1,A.eval ω))
  have grad (ω : UnitSphere₃) (v : V) :
      (fun t => O.gradientAt A ω s v t - O'.gradientAt A ω s v t) ∈ decayingSpan V :=
    decay_radius (decay_sub (small v s (1,A.eval ω)) (small s v (1,A.eval ω)))
  have curl (ω : UnitSphere₃) (a v w : V) :
      (fun t => O.curlAt A ω s a v w t - O'.curlAt A ω s a v w t) ∈ decayingSpan V :=
    decay_add (grad ω w) (decay_radius (curr ω a v))
  refine ⟨hi,?_,?_,?_⟩
  · intro ω hω i
    let v := F.oneForm (spaceVector (halfSite ω)) (spinUnit i)
    exact cut_repair (C := C) (M := C.logN (halfSite ω) s v)
      (K := O.gradientAt A ω s v) (K' := O'.gradientAt A ω s v)
      (surface.gradient ω hω i) (grad ω v)
  · intro ω hω u hu hp
    let a := F.rayCurrent u
    exact cut_repair (C := C) (M := C.logCurrent (halfSite ω) s a)
      (K := O.rayValue A ω s a) (K' := O'.rayValue A ω s a)
      (surface.current ω hω u hu hp) (curr ω s a)
  · intro ω hω u hu hp
    let a := F.rayCurrent u
    let v := F.oneForm (spaceVector (halfSite ω)) (conj u)
    let w := Y.primitive u (halfSite ω)
    exact cut_repair (C := C) (M := Y.logPrimitive u (halfSite ω) s)
      (K := O.curlAt A ω s a v w) (K' := O'.curlAt A ω s a v w)
      (surface.curl ω hω u hu hp) (curl ω a v w)

#print axioms XuGap.NativeSchwartz.surface_transfer
end XuGap.NativeSchwartz
