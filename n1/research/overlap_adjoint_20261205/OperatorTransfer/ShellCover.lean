import RayDivision
import XuGap.Subdivision

/-!
# Compact shell splitting for the individual fields

Each scalar piece uses the first real-meridian spinor in a
preassigned chart. The same finite list works in all bands.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


theorem scalar_probes {L : Finset UniformGradient.Chart} (h : Covered L) :
    ∃ (n : ℕ) (p : Fin n → Probe L), ∀ k, ∑ i, (p i).test.f k = shell.f k := by
  let U := fun c : ↥L => c.val.frame.patch
  have hU : tsupport shell.f ⊆ ⋃ c, U c := by
    intro k hk
    obtain ⟨c,hc,ha⟩ := mem_iUnion₂.mp (h hk)
    apply mem_iUnion.mpr
    refine ⟨⟨c,hc⟩,c.inside (subset_closure (s := Function.support (⇑c.bump)) ?_)⟩
    change c.bump k ≠ 0
    rw [c.bump.one_of_mem_closedBall (Metric.ball_subset_closedBall ha)]
    exact one_ne_zero
  obtain ⟨n,f,c,hf,eq⟩ := smooth_subdivision shell U (fun i => i.val.frame.open_patch) hU
  exact ⟨n,fun i => ⟨(c i).val,(c i).property,(c i).val.frame.realLine.w,
    (c i).val.frame.x,Or.inl ⟨rfl,Or.inl rfl⟩,f i,fun _ h => (hf i h).2⟩,eq⟩

theorem pieces {n : ℕ} {B : ℝ → OpH} {d : ℝ} {f : CompactTransfer}
    (a : Fin n → CompactTransfer) (sum : ∀ k, ∑ i, (a i).f k = f.f k)
    (h : ∀ i, annularPower m B d (a i)) : annularPower m B d f := by
  choose C hC using h
  refine ⟨∑ i, C i,fun e he ρ hr => ?_⟩
  have eq : (atScale f e ρ).f = ∑ i, (atScale (a i) e ρ).f := by
    funext k
    rw [Finset.sum_apply]
    exact (sum _).symm
  rw [← transfer_line,eq,map_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [transfer_line]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i e he ρ hr)

theorem same_power {A B : ℝ → OpH} {d : ℝ} {f : CompactTransfer}
    (h : annularPower m A d f) (eq : ∀ e, 0 < e → A e = B e) :
    annularPower m B d f := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun e he ρ hr => ?_⟩
  rw [← eq e he.1]
  exact hC e he ρ hr

theorem field_span {n : ℕ} {B : ℝ → OpH} {d : ℝ} {f : CompactTransfer}
    (A : Fin n → ℝ → OpH) (c : Fin n → ℂ)
    (eq : ∀ e, 0 < e → B e = ∑ i, c i • A i e)
    (h : ∀ i, annularPower m (A i) d f) :
    annularPower m B d f := by
  choose C hC using h
  refine ⟨∑ i, ‖c i‖ * C i,fun e he ρ hr => ?_⟩
  rw [eq e he.1,map_sum,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,mul_assoc (‖c i‖) (C i),mul_assoc (‖c i‖)]
  exact mul_le_mul_of_nonneg_left (hC i e he ρ hr) (norm_nonneg _)

#print axioms XuGap.EnergyUnits.scalar_probes
#print axioms XuGap.EnergyUnits.pieces
#print axioms XuGap.EnergyUnits.same_power
#print axioms XuGap.EnergyUnits.field_span
end EnergyUnits
end XuGap
