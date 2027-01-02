import TargetThinRank.Rank

/-! The full limiting kernel itself is a plane for all late cuts. This converse concerns the measured tests alone. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {Ω : Type} {l : Filter Ω} {A : Ω → I → E →L[ℂ] ℂ}

theorem forward (f : ∀ i, Tendsto (fun a => A a i) l (𝓝 (F i)))
    (s : Finset I) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ a in l, passes (A a) s δ (common F) := by
  have z : ∀ᶠ a in l, ∀ i ∈ s, dist (A a i) (F i) < δ :=
    (eventually_all_finset s).mpr fun i _ => Metric.tendsto_nhds.mp (f i) δ p
  filter_upwards [z] with a k x hx i hi
  have b := (A a i - F i).le_opNorm x
  rw [_root_.sub_apply,mem_common.mp hx i,sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (by rw [← dist_eq_norm]; exact (k i hi).le) (norm_nonneg _))

theorem exact_rank [FiniteDimensional ℂ E] [l.NeBot] {ν : ℕ}
    (f : ∀ i, Tendsto (fun a => A a i) l (𝓝 (F i))) :
    feasible l A ν ↔ ν ≤ Module.finrank ℂ (common F) := by
  refine ⟨lower_bound f,fun d s δ p => ?_⟩
  exact (forward f s p).frequently.mono fun _ b => ⟨common F,d,b⟩

end
end TargetThinRank

#print axioms TargetThinRank.forward
#print axioms TargetThinRank.exact_rank
