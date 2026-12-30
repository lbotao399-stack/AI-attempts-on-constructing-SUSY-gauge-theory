import VacuumStress.Current

/-! One vacuum vector per chart label and wall. Testing a single fixed energy cut does not enter the definition. Each fixed cut may use its own cofinal subsequence. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumStress

set_option maxHeartbeats 600000

open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}

def columnError (C : MultipletChart Z F) (U : SpinStress V) (a : ι) (g : SpaceTest)
    (j : HookIdx) (t : ℝ) : H :=
  (probeWord (Z.fields.smear a g).act (wallError C U j t) Z.fields.vacuum :
    J.resolution.smooth)

def sample (C : MultipletChart Z F) (U : SpinStress V) (a : ι) (j : HookIdx)
    (x : Momentum) (n : ℕ) : H :=
  columnError C U a (localSample x n) j n

def cutTests (C : MultipletChart Z F) (U : SpinStress V)
    (K : TensorBasis V) (z : ℕ → Momentum) : Prop :=
  ∀ (p : Bool) (k : K.L.indices) (j : HookIdx) (i m : ℕ) (ε : ℝ), 0 < ε →
    ∀ N : ℕ, ∃ n ≥ N, ‖J.cut m (sample C U (C.label p (K.basis k)) j (z i) n)‖ < ε

theorem vacuum_suffices (C : MultipletChart Z F) (U : SpinStress V) (p : Bool)
    (v : V) {g : SpaceTest} (hg : HasCompactSupport ⇑g) (j : HookIdx)
    {t : ℝ} (ht : 1 ≤ t) :
    columnError C U (C.label p v) g j t = 0 ↔
    probeWord (Z.fields.smear (C.label p v) g).act (wallError C U j t) = 0 := by
  constructor
  · intro h
    exact polynomial_zero (chart_error C U p v hg j ht) (Subtype.ext h)
  · intro h
    simp [columnError,h]

theorem cut_read (C : MultipletChart Z F) (U : SpinStress V) (a : ι) (g : SpaceTest)
    (j : HookIdx) (t : ℝ) (m : ℕ) (u : H) :
    errorRead C U a g j t ⟨J.cut m u,J.cut_smooth m u⟩ Z.fields.vacuum =
    ⟪u,J.cut m (columnError C U a g j t)⟫_ℂ :=
  (J.cut_band m).hermitian u _

#print axioms XuGap.VacuumStress.columnError
#print axioms XuGap.VacuumStress.sample
#print axioms XuGap.VacuumStress.cutTests
#print axioms XuGap.VacuumStress.vacuum_suffices
#print axioms XuGap.VacuumStress.cut_read

end XuGap.VacuumStress
