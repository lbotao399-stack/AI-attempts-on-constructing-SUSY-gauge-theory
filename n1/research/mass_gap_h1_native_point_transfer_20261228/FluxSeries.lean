import XuGap.ContinuumGap

/-! A sequence with the same finite local approximation in every spectator coordinate. Neither the coefficient sequence nor its norm must converge. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    (P₀ : Separated I V) (q : Module.End ℂ V)

def fluxSeries : Submodule ℂ (ℕ → I → ℂ) where
  carrier := { f | ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧
    ∃ Y : ℕ → V, (∀ n, Y n ∈ E) ∧ ∀ i,
      Tendsto (fun n => f n i - P₀.eval i (q (Y n))) atTop (𝓝 0) }
  zero_mem' := by
    refine ⟨⊥,inferInstance,fun _ => 0,fun _ => Submodule.zero_mem _,fun i => ?_⟩
    simp
  add_mem' := by
    rintro f g ⟨E,d,Y,m,h⟩ ⟨E',d',Y',m',h'⟩
    letI := d
    letI := d'
    refine ⟨E ⊔ E',inferInstance,Y + Y',fun n => Submodule.add_mem_sup (m n) (m' n),fun i => ?_⟩
    simpa only [Pi.add_apply,map_add,add_sub_add_comm,add_zero] using (h i).add (h' i)
  smul_mem' := by
    rintro c f ⟨E,d,Y,m,h⟩
    refine ⟨E,d,c • Y,fun n => E.smul_mem c (m n),fun i => ?_⟩
    simpa only [Pi.smul_apply,map_smul,← smul_sub,smul_zero] using (h i).const_smul c

theorem flux_zero_error {f : ℕ → I → ℂ}
    (e : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 0)) :
    f ∈ fluxSeries P₀ q := by
  refine ⟨⊥,inferInstance,0,fun _ => Submodule.zero_mem _,fun i => ?_⟩
  simpa only [Pi.zero_apply,map_zero,sub_zero] using e i

theorem flux_readout {f g : ℕ → I → ℂ} (e : ∀ i, ∀ᶠ n in atTop, f n i = g n i) :
    (fluxSeries P₀ q).mkQ f = (fluxSeries P₀ q).mkQ g := by
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply flux_zero_error
  intro i
  exact tendsto_const_nhds.congr' ((e i).mono fun n h => (sub_eq_zero.mpr h).symm)

#print axioms XuGap.NativeSchwartz.fluxSeries
#print axioms XuGap.NativeSchwartz.flux_zero_error
#print axioms XuGap.NativeSchwartz.flux_readout
end XuGap.NativeSchwartz
