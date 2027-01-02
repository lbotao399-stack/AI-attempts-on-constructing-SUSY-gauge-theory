import SelectedSector.Reference
import SelectedSector.Special
import XuGap.WilsonIdentity

/-! The actual ordered scalar entry yields the Wilson identity
for the full measured reference packet. Only a separated comparison
at the sampled radii is made. The dotted target and tensor slots
are supplied later by the reference shell itself. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar}
attribute [local instance] sphere_compact
variable {α : Type} [Fintype α] {ρ : SphereLaw} {flows : SphereFlows α}
    {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
    {modes : AngleModes ρ flows E'} {T : Type} {p : Separated T (N.Space Z)}
    {tests : T → ℝ → SpherePair (N.Space Z)} {table : WilsonTable E' (N.Space Z)}
    {τ : ℕ → ℝ}

omit [MeasurableSpace L] in
theorem Matching.mean {Φ : AngularWord p Unit} (hm : Matching N P I τ Φ)
    (R : Extraction) (hτ : Tendsto τ atTop atTop) :
    Φ.part (R.part τ hτ) () - ξ • N.unit Z = P.mean N R I := by
  apply p.detects
  intro j
  rw [map_sub,map_smul,smul_eq_mul,←Φ.test_part,
    P.value R hτ (testClass N I p j) (p.eval j (N.unit Z)) _ (hm j),P.chosen]
  rfl

def Matching.wilson (d : OrderedOPE (O.special N) modes table p tests (N.phi Z))
    (hm : Matching N P I τ d.average.word) (R : Extraction) (hτ : Tendsto τ atTop atTop)
    (h : NeutralAction M I neutral) (sq : point Z.fields (false,s) ^ 2 = ξ) (hn : ξ ≠ 0) :
    WilsonIdentity (O.lorentz N) table (R.part τ hτ) (N.phi Z) (N.unit Z) where
  source := O.scalarField N
  scalar := O.invariant N
  unit := O.unit_fixed N
  Y := P.preimage N R I O
  relation := by
    rw [←d.collision,N.point_mean,sq,hm.mean R hτ,HookFrame.q_unit]
    exact (P.q_read N O R I h).symm
  nonzero := by rw [N.point_mean,sq]; exact hn

theorem Matching.primitive (d : OrderedOPE (O.special N) modes table p tests (N.phi Z))
    (hm : Matching N P I τ d.average.word) (R : Extraction) (hτ : Tendsto τ atTop atTop)
    (h : NeutralAction M I neutral) (sq : point Z.fields (false,s) ^ 2 = ξ) (hn : ξ ≠ 0) :
    N.equiv Z (hm.wilson d R hτ h sq hn).Y =
      descentPhase⁻¹ • M.a (turn_to_one B I.j).choose (I.earlier (P.primitive R)) :=
  (N.equiv Z).apply_symm_apply _

#print axioms XuGap.SelectedSector.Matching.mean
#print axioms XuGap.SelectedSector.Matching.wilson
#print axioms XuGap.SelectedSector.Matching.primitive
end XuGap.SelectedSector
