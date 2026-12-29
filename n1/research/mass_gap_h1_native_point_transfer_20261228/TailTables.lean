import D4Bridge.SurfaceContinuity
import XuGap.WilsonIdentity

/-! Two finite Wilson tables that agree eventually have a difference in the algebraic span of exponentially decaying columns, including their full initial histories. -/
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

variable {c : FinitePart} {l : V}

def equalProfiles (O O' : WilsonTable E V) : Prop :=
  ∀ᶠ t in atTop, ∀ (v w : V) (p : ℂ × E), O'.value v w p t = O.value v w p t

theorem finite_head (O : WilsonTable E V) (v w : V) (p : ℂ × E) (b : ℝ) :
    (fun t => if b ≤ t then 0 else O.value v w p t) ∈ decayingSpan V := by
  let a := fun j t => if b ≤ t then (0:ℂ) else O.c j t
  have h (j) : exponentialTail (a j) := by
    refine ⟨0,1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop b] with t ht
    simp [a,ht]
  have e : (fun t => if b ≤ t then 0 else O.value v w p t) =
      ∑ j, fun t => a j t • O.op j p v w := by
    funext t
    by_cases ht : b ≤ t <;> simp [a,ht,WilsonTable.value,Finset.sum_apply]
  rw [e]
  exact (decayingSpan V).sum_mem fun j _ => decaying_column (h j) _

theorem tail_tables (h : equalProfiles O O') (v w : V) (p : ℂ × E) :
    (fun t => O.value v w p t - O'.value v w p t) ∈ decayingSpan V := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  have a := (decayingSpan V).sub_mem (finite_head O v w p b) (finite_head O' v w p b)
  refine Eq.mp (congrArg (fun x => x ∈ decayingSpan V) ?_) a
  funext t
  by_cases ht : b ≤ t
  · simp only [Pi.sub_apply,if_pos ht,hb t ht,sub_self]
  simp only [Pi.sub_apply,if_neg ht]

theorem tail_surface (h : equalProfiles O O') (surface : SurfaceRemainders Y A O s)
    (a : O'.integrable) : SurfaceRemainders Y A O' s :=
  surface_transfer surface a (tail_tables h)

#print axioms XuGap.NativeSchwartz.equalProfiles
#print axioms XuGap.NativeSchwartz.finite_head
#print axioms XuGap.NativeSchwartz.tail_tables
#print axioms XuGap.NativeSchwartz.tail_surface
end XuGap.NativeSchwartz
