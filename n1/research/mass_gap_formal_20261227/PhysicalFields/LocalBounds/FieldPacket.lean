import LocalBounds.SlotFields
import LocalBounds.OffsetBasis
/-! Recover the full (even plus odd) insertion at a point from the
two sampled components. This works for arbitrary mixed fields. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H

variable {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}

def Compose.testOp (q : Charges g F.grade) (label : Bool → V → Λ) (b : V)
    (f : hookTests.compact) : Ops D :=
  F.read g q.positive hookTests (label false b) f +
    F.read g q.positive hookTests (label true b) f

theorem Compose.test_op_act (h : sampleLabels M encode label)
    (b : V) (f : hookTests.compact) :
    (testOp q label b f).act = D1.tested M (encode f) b :=
  congrArg₂ (· + ·) ((h false b).2 f) ((h true b).2 f)

theorem Compose.sample_packet (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (he : 0 < e)
    {b : V} {W : hookTests.compact → Ops D}
    (hw : ∀ f, (W f).act = D1.tested M (encode f) b) :
    Tendsto (fun n => cutAt s e (W ⟨_,Packet.standard.valid hookTests n⟩))
      atTop (𝓝 (readFromTests (samples_physical loc h) e b)) := by
  let X := readFromTests (samples_physical loc h) e b
  have lim : Tendsto (Packet.standard.p.test ((m.tr e).orbit X)) atTop (𝓝 X) := by
    have k := Packet.standard.p.point ((m.tr e).differentiable X).continuous ((m.tr e).bound X)
    rwa [(m.tr e).origin] at k
  refine lim.congr' (Eventually.of_forall fun k => ?_)
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [entry_packet (read_entry (samples_physical loc h) he b),word_matrix s he,hw]
  rfl

def Compose.rayStep (M : PointMultiplet q.physical V τ) (z : Z) : Module.End ℂ V :=
  conj z.1 • UniformGradient.pz M z 0 + conj z.2 • UniformGradient.pz M z 1

theorem Compose.ray_step_test (M : PointMultiplet q.physical V τ) (z : Z) (f : τ) (b : V) :
    D1.tested M f (rayStep M z b) =
      translationAction (generatorField g (direction z)).act (D1.tested M f b) := by
  rw [generator_act q,null_action]
  simp only [D1.tested,rayStep,UniformGradient.pz,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,M.hd,nullDerivative,spinDerivative]

theorem Compose.bar_step_test (M : PointMultiplet q.physical V τ) (z : Z) (f : τ) (b : V)
    (even : M.smear f true b = 0) :
    D1.tested M f (D1.barz M (perp z) b) =
      rotatedAction (dottedField q z).act false (D1.tested M f b) := by
  rw [dotted_act q,← spin_charge,D1.tested,smear_bar,D1.tested,even,add_zero]
  simp only [D1.barz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,M.hbar,Bool.not_false,even,map_zero,smul_zero,zero_add]

theorem Compose.sample_translation (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (he : 0 < e) (z : Z) (b : V) :
    let j := readFromTests (samples_physical loc h) e
    j (rayStep M z b) = bareP g he.le z (j b) := by
  let W (f : hookTests.compact) := translationAction (generatorField g (direction z))
    (testOp q label b f)
  have hw (f : hookTests.compact) : (W f).act = D1.tested M (encode f) (rayStep M z b) := by
    rw [ray_step_test,← test_op_act h]
    rfl
  have lim := sample_packet loc h he (test_op_act h b)
  refine tendsto_nhds_unique (sample_packet loc h he hw)
    (((bareP g he.le z).continuous.tendsto _ |>.comp lim).congr' ?_)
  filter_upwards with k
  simp only [Function.comp_apply,cutAt,dif_pos he,W]
  exact (bare_translation g he z _).symm

theorem Compose.sample_dotted (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (he : 0 < e) (z : Z) (b : V)
    (even : ∀ f : hookTests.compact, M.smear (encode f) true b = 0) :
    let j := readFromTests (samples_physical loc h) e
    j (D1.barz M (perp z) b) = bareQ q he.le z (j b) := by
  let W (f : hookTests.compact) := rotatedAction (dottedField q z) false (testOp q label b f)
  have hw (f : hookTests.compact) : (W f).act =
      D1.tested M (encode f) (D1.barz M (perp z) b) := by
    rw [bar_step_test M z _ b (even f),← test_op_act h]
    rfl
  have lim := sample_packet loc h he (test_op_act h b)
  refine tendsto_nhds_unique (sample_packet loc h he hw)
    (((bareQ q he.le z).continuous.tendsto _ |>.comp lim).congr' ?_)
  filter_upwards with k
  simp only [Function.comp_apply,cutAt,dif_pos he,W]
  exact (bare_charge q he.le z _).symm

#print axioms XuGap.Compose.test_op_act
#print axioms XuGap.Compose.sample_packet
#print axioms XuGap.Compose.ray_step_test
#print axioms XuGap.Compose.bar_step_test
#print axioms XuGap.Compose.sample_translation
#print axioms XuGap.Compose.sample_dotted
end XuGap
