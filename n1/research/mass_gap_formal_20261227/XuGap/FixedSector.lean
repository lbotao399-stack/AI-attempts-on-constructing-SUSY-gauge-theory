import XuGap.FixedWords
import XuGap.RootGap

/-!
# Changing the adjoint naming convention leaves all spectral data fixed
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F)
variable {f : HookFn} {v : V} {d : ℝ}
variable {U : SpinStress V} {κ : ℝ} {l : ℂ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (h : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hl : l = Complex.I ∨ l = -Complex.I)
    (i : TripleIndex → ι)
    (matchTest : ∀ p, C.represents (i p) (cartesian (F.tensor U κ l) p.1 p.2.1 p.2.2))


def ContinuumSector.fixedNames (Z : ContinuumSector J Λ ι) : ContinuumSector J Λ ι :=
  { Z with fields := Z.fields.fixedNames, cyclic := Z.fields.fixed_cyclic Z.cyclic }

def MultipletChart.fixedNames : MultipletChart Z.fixedNames F :=
  ⟨C.test,C.label,C.sample⟩

theorem MultipletChart.fixed_full : C.fixedNames.full = C.full := rfl

theorem MultipletChart.fixed_test {a : ι} (e : C.represents a v) :
    C.fixedNames.represents a v := e

def StressSystem.fixedNames (D : StressSystem Z.fields i) :
    StressSystem Z.fixedNames.fields i :=
  ⟨D.T,D.J,D.c,D.conserve,D.localT,D.localJ,D.exchange,D.last,D.identity,D.ordinary⟩

theorem StressSystem.fixed_T (D : StressSystem Z.fields i) :
    (StressSystem.fixedNames i D).T = D.T := rfl

#print axioms XuGap.MultipletChart.fixed_full
#print axioms XuGap.MultipletChart.fixed_test
#print axioms XuGap.StressSystem.fixed_T

end XuGap
