import D4Bridge.TailTables
import XuGap.RadialBasis

/-! A finite part extending ordinary limits only sees the germ of each tested scalar. The same primitive and the same nonzero mean survive deletion of redundant columns. -/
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

theorem tested_collision (O : WilsonTable E V) (s : V)
    (c : FinitePart) (f : V →ₗ[ℂ] ℂ) :
    f (O.collision c s) = c.value (fun t => f (O.value s s (1,0) t)) := by
  have e : (fun t => f (O.value s s (1,0) t)) =
      ∑ j, f (O.op j (1,0) s s) • O.c j := by
    funext t
    simp only [WilsonTable.value,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm]
  rw [e]
  simp only [WilsonTable.collision,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem tail_collision (h : equalProfiles O O') (c : FinitePart) (s : V) :
    O.collision c s = O'.collision c s := by
  apply output_ext
  intro f
  rw [tested_collision,tested_collision,← sub_eq_zero,← map_sub]
  apply c.limit
  simpa only [map_sub] using decaying_zero (decaying_map (tail_tables h s s (1,0)) f)

def tail_identity (h : equalProfiles O O') (X : WilsonIdentity R O c s l) :
    WilsonIdentity R O' c s l where
  source := X.source
  scalar := X.scalar
  unit := X.unit
  Y := X.Y
  relation := by rw [← tail_collision h]; exact X.relation
  nonzero := X.nonzero

#print axioms XuGap.NativeSchwartz.tested_collision
#print axioms XuGap.NativeSchwartz.tail_collision
#print axioms XuGap.NativeSchwartz.tail_identity
end XuGap.NativeSchwartz
