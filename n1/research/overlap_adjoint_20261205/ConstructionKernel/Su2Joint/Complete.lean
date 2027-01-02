import Su2Joint.SourceDensity

/-! The original sign and ordered coefficients, the sharp volume cost and the exact source supremum hold simultaneously for one density. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type} [DecidableEq J] [Fintype J]
variable (F : Config n → J → Test (Slot n)) (h : ∀ j i, Bounded n (fun U => F U j i))

omit [DecidableEq J] [Fintype J] in
include h in
theorem row_sup (U : Config n) (j : J) : len (F U j) ≤ ⨆ V, len (F V j) := by
  choose M _ hb using fun i => (h j i).2
  apply le_ciSup _ U
  refine ⟨Real.sqrt (∑ i, (M i)^2),?_⟩
  rintro _ ⟨V,rfl⟩
  apply (sq_le_sq₀ (len_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [len_sq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i V) 2)

theorem loaded_read (D : Relative n) (U : Config n) {k : ℕ} (q : Fin k → J) (p : Bra (Slot n)) :
    ((loadRows F h D).extract (List.ofFn q)).physical.read U p =
      (-1:ℂ)^(k*(k-1)/2) * D.physical.read U (p * blade (F U ∘ q)) := by
  change reference n (p * ((loadRows F h D).extract (List.ofFn q)).value U) =
    _ * reference n (p * blade (F U ∘ q) * D.value U)
  rw [loaded_order,mul_smul_comm,map_smul,smul_eq_mul,mul_assoc]

variable (r : FixedRegulator) (m : ℝ)
  (R : r.gaugeConfig → J → Test r.slots) (b : ∀ j i, Bounded r.geometry.n (fun U => R U j i))

theorem loaded_physical (U : r.gaugeConfig) {k : ℕ} (q : Fin k → J) :
    ((loadRows R b (actual r m)).extract (List.ofFn q)).physical.read U 1 =
      (gaugeDensity r.beta U:ℂ) * leftSourceCoefficient U m k (R U ∘ q) := by
  rw [loaded_read,exact_read,one_mul,field_read,leftSourceCoefficient,mul_left_comm]

theorem complete_cost (ρ : Weights J) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    (loadRows R b (actual r m)).cost ρ ≤ Real.exp
      ((6 * Real.log 2 + 6*r.beta - 12 + 24*(2-m)) * (r.geometry.n:ℝ)^4 +
        2 * ∑ j, ρ.value j * (⨆ U, len (R U j))) := by
  rw [add_comm,Real.exp_add]
  exact (loaded_cost R b ρ (actual r m) _ (row_sup R b)).trans
    (mul_le_mul_of_nonneg_left (sharp_cost _ _ hm) (Real.exp_pos _).le)

end XuGap.Su2Construction.Joint
end
