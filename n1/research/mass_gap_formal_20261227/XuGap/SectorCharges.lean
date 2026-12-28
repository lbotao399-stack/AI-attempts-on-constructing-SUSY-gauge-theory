import XuGap.RealSmear
import XuGap.SectorWard
import XuGap.ShortSeed

/-!
# The charge of an actual list of real components

The smearing in each coordinate direction uses the same compact
profiles at all radii. Formal symmetry follows on the original core.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (F : ContinuumFields R ι)

variable (i : TripleIndex → ι)

/-- The lower components of the coordinate vector used as the test
in the raised stress charge. The resulting action is by lower P_j. -/
def hookAxis (j : HookIdx) : HookIdx → ℝ := fun k => if k = j then hookSign j else 0

def chargeTest (j : HookIdx) (p : TripleIndex) (r : ℝ) :=
  hookScale r (hookComponent (hookAxis j) p)

theorem chargeTest_compact {r : ℝ} (hr : 0 < r) (j : HookIdx) (p : TripleIndex) :
    HasCompactSupport (chargeTest j p r).val :=
  (hookComponent_compact (hookAxis j) p).comp_smul (inv_ne_zero hr.ne')

def ContinuumFields.tensors (p : TripleIndex) :
    HookFn →ₗ[ℝ] Module.End ℂ R.smooth := F.hookOperator (i p)

def ContinuumFields.localCharge (j : HookIdx) (r : ℝ) :=
  hookCharge (F.tensors i) (hookAxis j) r

theorem ContinuumFields.charge_apply (j : HookIdx) (r : ℝ) (u : R.smooth) :
    (F.localCharge i j r u : H) =
      ∑ p, (F.tensors i p (chargeTest j p r) u : H) := by
  unfold localCharge hookCharge
  rw [LinearMap.sum_apply,Submodule.coe_sum]
  rfl

theorem ContinuumFields.charge_sample (j : HookIdx) {r : ℝ} (hr : 0 < r) (u v : R.smooth) :
    ⟪(u : H),(F.localCharge i j r v : H)⟫_ℂ =
      ∑ p, ∫ x, hookProfile (hookAxis j) p (r⁻¹ • x) * (F.form (i p)).read x u v := by
  rw [F.charge_apply,inner_sum]
  exact Finset.sum_congr rfl fun p _ =>
    F.hook_sample (i p) (chargeTest j p r) (chargeTest_compact hr j p) u v

theorem ContinuumFields.charge_real (hi : ∀ p, F.conjugate (i p) = i p)
    (j : HookIdx) {r : ℝ} (hr : 0 < r) : SymmetricOnCore (F.localCharge i j r) := by
  intro u v
  rw [F.charge_apply,F.charge_apply,inner_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro p _
  let f := chargeTest j p r
  have hf := chargeTest_compact hr j p
  let g := realSpaceTest f hf
  have hg : ∀ x, conj (g x) = g x := fun _ => Complex.conj_ofReal _
  unfold tensors
  rw [F.hook_compact _ _ hf,(F.smear (i p) g).formal,
    F.real_on_core (hi p) (realSpaceTest_compact f hf) hg]

/-- Physical distributional hypotheses on the marked component of
the stress identity and the ordinarily normalized stress charge. -/
def ContinuumFields.stressInputs : Prop :=
  ∀ a (g : SpaceTest), HasCompactSupport (⇑g : Momentum → ℂ) →
    ∃ (K : Set Momentum) (B : RaisedStress (Module.End ℂ R.smooth) K)
      (J : DualCurrent (Module.End ℂ R.smooth) K) (c : ℝ),
      IsCompact K ∧
      WeakHook (fun p => (probeWord (F.smear a g).act).comp (F.tensors i p)) B J c ∧
      ∀ᶠ r in atTop, StressLaw B (fun k => probeWord (F.smear a g).act (F.raisedP k)) r

theorem ContinuumFields.stress_translation (w : F.stressInputs i) :
    F.compactLaw (F.tensors i) := by
  intro a g hg
  obtain ⟨K,B,J,c,hK,hw,hp⟩ := w a g hg
  exact hook_translates hK hw hp

#print axioms XuGap.chargeTest_compact
#print axioms XuGap.ContinuumFields.charge_apply
#print axioms XuGap.ContinuumFields.charge_sample
#print axioms XuGap.ContinuumFields.charge_real
#print axioms XuGap.ContinuumFields.stress_translation

end XuGap
