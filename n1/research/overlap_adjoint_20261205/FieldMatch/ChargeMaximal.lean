import ChargeCutDomain

/-!
# Bounded charges on all nested cuts characterize the maximal domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
open Continuum (Sector Motion Generators Charges Grading Ops)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {e : Grading s} {q : Charges g e}

theorem dagger_maximal {A : Ops D} (a : reducesEnergy s A) :
    A.dagger.unbounded.adjoint = A.unbounded.closure := by
  rw [← A.dagger.closure_adjoint s.dense,← maximal_dagger a,
    A.closure_adjoint s.dense,A.double_adjoint s.dense]

theorem cut_domain {A : Ops D} (a : reducesEnergy s A) (x : H) :
    x ∈ A.unbounded.closure.domain ↔
    ∃ C : ℝ, ∀ n : ℕ, ‖A.act (s.cut.core (Nat.cast_nonneg n) x)‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨y,hxy⟩ := LinearPMap.mem_domain_iff.mp h
    refine ⟨‖y‖,fun n => ?_⟩
    rw [Submodule.coe_norm, (cut_graph a x y).mp hxy n]
    simpa only [one_mul] using (s.P n).le_of_opNorm_le (s.cut.contract n (Nat.cast_nonneg n)) y
  rintro ⟨C,h⟩
  rw [← dagger_maximal a]
  apply (A.dagger.unbounded.mem_adjoint_domain_iff x).mpr
  let L := (innerSL ℂ x).toLinearMap.comp (D.subtype.comp A.dagger.act)
  have k (v : D) : ‖L v‖ ≤ C*‖v‖ := by
    apply le_of_tendsto ((s.exhaust x).inner (𝕜 := ℂ)
      (tendsto_const_nhds (x := (A.dagger.act v:H)))).norm
    filter_upwards with n
    change ‖⟪s.cut.core (Nat.cast_nonneg n) x,A.dagger.act v⟫_ℂ‖ ≤ _
    rw [← A.pair]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h n) (norm_nonneg _))
  exact (L.mkContinuous C k).continuous

theorem cut_squares {A : Ops D} (a : reducesEnergy s A) (x : H) :
    x ∈ A.unbounded.closure.domain ↔
    ∃ C : ℝ, ∀ n : ℕ, ‖A.act (s.cut.core (Nat.cast_nonneg n) x)‖^2 ≤ C := by
  rw [cut_domain a]
  constructor
  · rintro ⟨C,h⟩
    exact ⟨C^2,fun n => pow_le_pow_left₀ (norm_nonneg _) (h n) _⟩
  rintro ⟨C,h⟩
  refine ⟨Real.sqrt C,fun n => ?_⟩
  exact Real.le_sqrt_of_sq_le (h n)

#print axioms XuGap.EnergyUnits.dagger_maximal
#print axioms XuGap.EnergyUnits.cut_domain
#print axioms XuGap.EnergyUnits.cut_squares

end EnergyUnits
end XuGap
