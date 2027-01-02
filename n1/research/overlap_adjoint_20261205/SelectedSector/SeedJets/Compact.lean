import SeedJets.Haar

/-! A unit bound at order zero with a single derivative rate for the fixed smooth extension. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory WickJets KernelJets
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {u : E} {D L B : ℝ}
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}
    {f q : chart → E → ℂ} {P : chart → ℝ} {a : chart → ℂ}

theorem finite_cap {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}
    (h : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (N : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k ≤ N, ∀ v, ‖iteratedFDeriv ℝ k g v‖ ≤ B := by
  choose c he using fun k : ℕ => (hc.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (h.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (show (k:ℕ∞) ≤ ⊤ from le_top)))
  refine ⟨1 + ∑ k ∈ Finset.range (N+1), |c k|,le_add_of_nonneg_right (by positivity),?_⟩
  intro k hk v
  exact (he k v).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun i => |c i|) (fun i _ => abs_nonneg _) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one)))

def haarCap (N : ℕ) := (finite_cap haar_smooth haar_compact N).choose

theorem haar_le (N : ℕ) : 1 ≤ haarCap N :=
  (finite_cap haar_smooth haar_compact N).choose_spec.1

theorem haar_price {t : ℝ} {v : E → Fin 3 → ℝ} (ht : t ≤ 1) (hd : 0 ≤ D)
    (s : HeldChart.speed N u t D v) :
    priced N u (ProtectedIntegral.charge N D (haarCap N)) 1 (fun w => haar (v w)) := by
  have hb := zero_le_one.trans (haar_le N)
  have p := FrozenLog.compose s ht hd haar_smooth hb
    (fun k hk => (finite_cap haar_smooth haar_compact N).choose_spec.2 k hk _)
  refine p.shrink (haar_unit _) hd ?_ ?_
  · exact le_mul_of_one_le_right hd (le_add_of_nonneg_right (by positivity))
  rw [ProtectedIntegral.charge,mul_one]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.finite_cap
#print axioms XuGap.SeedJets.haarCap
#print axioms XuGap.SeedJets.haar_le
#print axioms XuGap.SeedJets.haar_price
