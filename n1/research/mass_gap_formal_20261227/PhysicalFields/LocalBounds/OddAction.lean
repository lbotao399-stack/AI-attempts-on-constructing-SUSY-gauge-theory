import LocalBounds.ChargeOrder
import LocalBounds.FrameSmear
/-! The D1 real-smear charge theorem evaluates an odd variation on the
original physical cut. The stress projection is not used in the estimate. -/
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



theorem Compose.null_odd (M : PointMultiplet q.physical V τ) (z : Z) :
    D1.OddField M (diag (odd M) z) := by
  intro f
  simp [diag,odd,lin,M.hbar,M.hJ]

theorem Compose.odd_cut_action {he : 0 ≤ e} (G : D1.RealSmears M q.cut he)
    (i : Fin 2) (x : V) (hx : D1.OddField M x) :
    G.read (M.Q i x) = descentPhase • D1.anti (q.physical.cutQ q.cut he i) (G.read x) := by
  have hc : ∀ n, CoreAdjoint (D1.tested M (G.test n) 0) (D1.tested M (G.test n) 0) := by
    intro n u v
    simp [D1.tested]
  exact D1.point_charge (D1.generated G (0:V) 1 hc) i x hx

theorem Compose.odd_action_order
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    {Δ : ℝ} {x : V} (hx : D1.OddField M x)
    (low : x ∈ powerSpace read Δ) (i : Fin 2) :
    M.Q i x ∈ powerSpace read (Δ+1/2) := by
  obtain ⟨C,hC,b⟩ := low
  refine ⟨‖descentPhase‖ * (4*C),by positivity,?_⟩
  intro e he
  have he' := he.1
  have hU := (q.physical.op_norm q.cut he'.le i).1
  have hA := b e he
  have eq := odd_cut_action (G e he') i x hx
  rw [(same e he').2,D1.anti_apply] at eq
  rw [eq,norm_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hU hA (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hA hU (norm_nonneg _) (by positivity)))).trans_eq ?_)
  rw [Real.rpow_add he',Real.sqrt_eq_rpow]
  ring

#print axioms XuGap.Compose.null_odd
#print axioms XuGap.Compose.odd_cut_action
#print axioms XuGap.Compose.odd_action_order
end XuGap
