import TargetThinRows.Native

/-! One ladder supplies all three moving-row inputs to the previously verified dimension argument. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}
variable {J Ω : Type} [Fintype J] {b : Module.Basis J ℂ E} {B : ℝ}
    {l : Filter Ω} {S : Ω → Tower E ν}

def start (l : Filter Ω) (b : Module.Basis J ℂ E) (S : Ω → Tower E ν) : Prop :=
  Tendsto (fun k => (S k).ratio) l atTop ∧ ∃ (u : Probes S) (B : ℝ), initial l b S u B

theorem assemble {I : Type} {T : I → Experiment X.R E} {S : ℕ × ℕ → Tower E ν}
    (hc : IsCutoff c) (h : start stages b S) (w : tested X c β φ ψ T S) :
    ∃ (P : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ) (D : ℝ), 0 ≤ D ∧
      (∀ᶠ k in stages, triangular (S k).ground (P k) D) ∧
      (∀ i, Tendsto (fun k => (S k).ground i - (S k).upper i) stages (𝓝 0)) ∧
      onRows X c β φ ψ T (fun k => (S k).lift) (fun k => (S k).upper) D := by
  obtain ⟨grow,u,B,hB⟩ := h
  have hb : 1 ≤ cost b B := le_max_left _ _
  obtain ⟨P,t⟩ := supply hb (read_ground hB)
  have hp := (inv_pos.mpr (threshold_pos ν hb)).le
  exact ⟨P,_,hp,t,ladder_error grow,actual_rows hc hp w⟩

theorem effective_bound {u : Probes S}
    (hb : initial l b S u B) (grow : Tendsto (fun k => (S k).ratio) l atTop) :
    ∀ᶠ k in l, TargetThinRank.lower (S k).upper (threshold ν (cost b B) / 2) := by
  have hl := forward_bound (show 1 ≤ cost b B from le_max_left _ _) (read_ground hb)
  have he : Tendsto (fun k => ∑ i, ‖(S k).ground i - (S k).upper i‖) l (𝓝 0) := by
    simpa only [norm_zero,Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun i _ => (ladder_error grow i).norm)
  have hp := half_pos (threshold_pos ν (show 1 ≤ cost b B from le_max_left _ _))
  filter_upwards [hl,he.eventually (gt_mem_nhds hp)] with k t e
  exact retain t e.le

end
end TargetThinRows

#print axioms TargetThinRows.start
#print axioms TargetThinRows.assemble
#print axioms TargetThinRows.effective_bound
