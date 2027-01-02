import SelectedSector.ScalarLift
import SelectedSector.Special
import XuGap.WilsonIdentity

/-! A physical scalar collision without an A/P comparison on every
selected spectator. The reference component is found from the true
orbit of the scalar, not from an equivariant splitting. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
variable {I : Labels b q bar}
variable {T : Type} {p : Separated T (N.Space Z)} {L₀ : SiteData T (N.Space Z)}
attribute [local instance] sphere_compact
variable {α : Type} [Fintype α] {ρ : SphereLaw} {flows : SphereFlows α}
    {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    {modes : AngleModes ρ flows E'} {table : WilsonTable E' (N.Space Z)}
    {lift : OrbitalLift modes B}
    {rotation : PointRotation ((N.fields Z).rightHook.q (spinUnit 1))}

def Empty (N : Laws J Z.fields) (O : Orbit J M B) (p : Separated T (N.Space Z))
    (L₀ : SiteData T (N.Space Z)) : Prop :=
  ∃ i, p.eval i (N.unit Z) = 1 ∧ (∀ j v, p.eval i ((N.fields Z).bar j v) = 0) ∧
    EmptyWard (O.parity N) L₀ i ∧
    VacuumSite Z (false,s) (L₀.radius i) (fun y => L₀.obs i y (N.phi Z) (N.phi Z))

variable (h : Exclusion N I neutral p L₀ ρ) (shell : ScalarShell b q neutral)
    (w : SeparatedTests (O.parity N) p L₀) (a : Empty N O p L₀)
    (d : OrderedOPE (O.special N) modes table p L₀.angular (N.phi Z))
    (ha : WilsonAction (O.parity N) rotation lift table) (c : FinitePart)

include h shell w a d ha in
omit [FiniteDimensional ℂ V] in
theorem Exclusion.relation :
    ∃ v, table.collision c (N.phi Z) -
      (N.chart Z).mean (N.phi Z) ^ 2 • N.unit Z = (N.fields Z).bar 1 v := by
  obtain ⟨z,e⟩ := h.contains w.sums d.average c
  have he := angular_closed w (O.scalarField N) d.average c I.j
  obtain ⟨v,hv⟩ := remove_unit shell e he (O.scalarField N)
  obtain ⟨i,iv,ik,hw,hs⟩ := a
  have hm := empty_angular w (O.scalarField N) d.average c hw hs (N.tags.chiral s J.chiral)
  have ht := congrArg (p.eval i) hv
  rw [map_sub,map_smul,iv,smul_eq_mul,mul_one,ik,sub_eq_zero,hm] at ht
  rw [←ht,← N.point_mean,d.collision] at hv
  refine rotate_primitive O I.j ?_ v hv
  intro g
  rw [map_sub,map_smul,O.unit_fixed]
  have hi : (O.lorentz N).act g (N.phi Z) = N.phi Z := O.invariant N g
  simp only [WilsonTable.collision,map_sum,map_smul,ha.constant,hi]

def Exclusion.wilson (hn : point Z.fields (false,s) ^ 2 ≠ 0)
    (h : Exclusion N I neutral p L₀ ρ) (shell : ScalarShell b q neutral)
    (w : SeparatedTests (O.parity N) p L₀) (a : Empty N O p L₀)
    (d : OrderedOPE (O.special N) modes table p L₀.angular (N.phi Z))
    (ha : WilsonAction (O.parity N) rotation lift table) (c : FinitePart) :
    WilsonIdentity (O.lorentz N) table c (N.phi Z) (N.unit Z) where
  source := O.scalarField N
  scalar := O.invariant N
  unit := O.unit_fixed N
  Y := (h.relation shell w a d ha c).choose
  relation := by rw [HookFrame.q_unit]; exact (h.relation shell w a d ha c).choose_spec
  nonzero := by rw [N.point_mean]; exact hn

#print axioms XuGap.SelectedSector.Empty
#print axioms XuGap.SelectedSector.Exclusion.relation
#print axioms XuGap.SelectedSector.Exclusion.wilson
end XuGap.SelectedSector
