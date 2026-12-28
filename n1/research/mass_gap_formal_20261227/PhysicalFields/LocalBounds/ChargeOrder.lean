import LocalBounds.ReadOrder
import LocalBounds.ChargePacket

/-!
# A half power for an actual supercharge, and two packet transfers
-/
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


theorem Compose.charge_order (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {j : Λ} (h : ∀ f, (F.read g q.positive hookTests j f).act = scalarTest M encode v f)
    {Δ : ℝ} (low : singlePower (F.point j) Δ) (i : Fin 2) :
    M.Q i M.X ∈ powerSpace read (Δ+1/2) := by
  obtain ⟨C,_,hC,low⟩ := low
  refine ⟨‖descentPhase*M.cX‖ * (4*C),by positivity,?_⟩
  intro e he
  have he' := he.1
  have hU := (q.physical.op_norm q.cut he'.le i).1
  have hA := low e he
  rw [charge_packet loc a he' (G e he') (same e he').2 (test e he') h i,norm_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hU hA (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hA hU (norm_nonneg _) (by positivity)))).trans_eq ?_)
  rw [Real.rpow_add he',Real.sqrt_eq_rpow]
  ring

theorem Compose.diagonal_order (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {j : Λ} (h : ∀ f, (F.read g q.positive hookTests j f).act = nullField (M.fz (encode f)) z)
    (low : singlePower (F.point j) (5/2)) :
    diag (odd M) z ∈ powerSpace read (5/2) := by
  apply (power_read (X := F.point j) _ (by norm_num : (0:ℝ) ≤ 5/2)).mp low
  exact fun e he => packet_match loc a he (G e he) (same e he).2 (test e he)
    (fun f => (h f).trans (null_tested M _ _).symm)

theorem Compose.offset_power (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    {j : Λ} (h : ∀ f, (F.read g q.positive hookTests j f).act = offsetTest M encode w z f)
    (low : offsetVector M z (coordinates w) ∈ powerSpace read (5/2)) :
    singlePower (F.point j) (5/2) := by
  apply (power_read (X := F.point j) (read := read) (y := offsetVector M z (coordinates w))
    _ (by norm_num : (0:ℝ) ≤ 5/2)).mpr low
  exact fun e he => packet_match loc a he (G e he) (same e he).2 (test e he)
    (fun f => (h f).trans (offset_tested M _ _ _).symm)

#print axioms XuGap.Compose.charge_order
#print axioms XuGap.Compose.diagonal_order
#print axioms XuGap.Compose.offset_power
end XuGap
