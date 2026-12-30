import SelectedSector.LocalChange
import XuGap.SurfaceRemainders

/-! Preserve all three signed surface estimates in their original
order. No estimate of an unsigned physical pair is used. The small
quantity is the change of the local coefficient alone. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)
attribute [local instance] sphere_compact
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : AngleModes ρ G E) (O : WilsonTable E V)
    {α' : Type} {ρ' : SphereLaw} {G' : SphereFlows α'}
    {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (A' : AngleModes ρ' G' E') (O' : WilsonTable E' V)

def Changes (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (A' : AngleModes ρ' G' E') (O' : WilsonTable E' V) : Prop :=
  ∀ (ω : UnitSphere₃), ω.val 0 = 0 → ∀ v w : V, CutRemainder C (fun _ _ => 0)
    (fun t => O'.value v w (1,A'.eval ω) t - O.value v w (1,A.eval ω) t)

variable {C A O A' O'} (e : Changes C A O A' O')

include e in
theorem Changes.gradient (ω : UnitSphere₃) (hw : ω.val 0 = 0) (s v : V) :
    CutRemainder C (fun _ _ => 0)
      (fun t => O'.gradientAt A' ω s v t - O.gradientAt A ω s v t) := by
  have h := EnergyPair.radius C (EnergyPair.minus C (e ω hw v s) (e ω hw s v))
  simpa only [sub_zero,smul_zero,WilsonTable.gradientAt,←smul_sub,
    sub_sub_sub_comm] using h

include e in
theorem Changes.current (ω : UnitSphere₃) (hw : ω.val 0 = 0) (s a : V) :
    CutRemainder C (fun _ _ => 0)
      (fun t => O'.rayValue A' ω s a t - O.rayValue A ω s a t) := by
  simpa only [add_zero,WilsonTable.rayValue,sub_add_sub_comm] using
    EnergyPair.plus C (e ω hw a s) (e ω hw s a)

include e in
theorem Changes.curl (ω : UnitSphere₃) (hw : ω.val 0 = 0) (s a v w : V) :
    CutRemainder C (fun _ _ => 0) (fun t =>
      O'.curlAt A' ω s a v w t - O.curlAt A ω s a v w t) := by
  simpa only [smul_zero,add_zero,smul_sub,WilsonTable.curlAt,sub_add_sub_comm] using
    EnergyPair.plus C (e.gradient ω hw s w) (EnergyPair.radius C (e.current ω hw a v))

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {Y : SpecialTensor R} {s : V}

include e in
theorem Changes.surface (h : SurfaceRemainders Y A O s) (hi : O'.integrable) :
    SurfaceRemainders Y A' O' s where
  local_c := hi
  gradient ω hw i := change_local C (h.gradient ω hw i) (e.gradient ω hw s _)
  current ω hw u hu hp := change_local C (h.current ω hw u hu hp) (e.current ω hw s _)
  curl ω hw u hu hp := change_local C (h.curl ω hw u hu hp) (e.curl ω hw s _ _ _)

#print axioms XuGap.SelectedSector.Changes
#print axioms XuGap.SelectedSector.Changes.gradient
#print axioms XuGap.SelectedSector.Changes.current
#print axioms XuGap.SelectedSector.Changes.curl
#print axioms XuGap.SelectedSector.Changes.surface
end XuGap.SelectedSector
