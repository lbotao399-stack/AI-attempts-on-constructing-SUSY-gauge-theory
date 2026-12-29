import D4Bridge.ScalarGerms

/-! Common tail reduction of any finite list. The selected functions are actual members of the input list and the recombined vectors stay in the original span. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {n k : ℕ} {f : Fin n → ℝ → ℂ}

theorem radial_subset (f : Fin n → ℝ → ℂ) :
    ∃ k, ∃ i : Fin k → Fin n, Function.Injective i ∧ RadialBasis (f ∘ i) ∧
    ∃ a : Fin n → Fin k → ℂ, ∀ᶠ t in atTop, ∀ j, f j t = ∑ l, a j l * f (i l) t := by
  obtain ⟨k,i,hi,hb,he⟩ := finite_basis_rows (lateZero.mkQ ∘ f)
  choose a ha using he
  refine ⟨k,i,hi,germ_independent hb,a,eventually_all.mpr ?_⟩
  intro j
  have eq : f j - ∑ l, a j l • f (i l) ∈ lateZero := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change lateZero.mkQ _ = 0
    rw [map_sub,map_sum,sub_eq_zero]
    simp only [map_smul]
    exact (ha j).symm
  change ∀ᶠ t in atTop, (f j - ∑ l, a j l • f (i l)) t = 0 at eq
  simpa only [Pi.sub_apply,sub_eq_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using eq

variable {U : Type} [AddCommGroup U] [Module ℂ U]

theorem radial_recombine (f : Fin n → ℝ → ℂ) (v : Fin n → U) :
    ∃ k, ∃ i : Fin k → Fin n, Function.Injective i ∧ RadialBasis (f ∘ i) ∧
    ∃ w : Fin k → U, (∀ l, w l ∈ Submodule.span ℂ (Set.range v)) ∧
      ∀ᶠ t in atTop, ∑ j, f j t • v j = ∑ l, f (i l) t • w l := by
  obtain ⟨k,i,hi,hb,a,ha⟩ := radial_subset f
  refine ⟨k,i,hi,hb,fun l => ∑ j, a j l • v j,?_,?_⟩
  · intro l
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  filter_upwards [ha] with t ht
  refine (Finset.sum_congr rfl (fun j _ => congrArg (· • v j) (ht j))).trans ?_
  simp only [Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

#print axioms XuGap.NativeSchwartz.radial_subset
#print axioms XuGap.NativeSchwartz.radial_recombine
end XuGap.NativeSchwartz
