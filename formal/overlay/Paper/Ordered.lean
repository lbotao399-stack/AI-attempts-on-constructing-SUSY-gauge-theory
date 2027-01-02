import Paper.AxialFields
import Paper.Smeared
import Paper.PositiveCutoff

/-! # Selection for the exact target test

Use the compactly supported, strictly ordered test of SuperYangMills.
Coincident sites contribute zero before integration over the links.
Both gauge laws can therefore use the same chirality restriction. -/

namespace Paper.Axial
open Matrix MeasureTheory Occupied
open scoped Matrix.Norms.L2Operator SchwartzMap
noncomputable section
variable {N : ℕ+} {k : ℕ}
variable (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
  (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f)
include hf

theorem ordered_injective (x : Fin k → Lattice N)
    (h : f (fun j => position a (x j)) ≠ 0) : Function.Injective x := by
  have r := hf.2 (subset_closure (show (fun j => position a (x j)) ∈ Function.support f from h))
  have e (i j : Fin k) (s : i < j) (u : x i = x j) : False := by
    have p : position a (x j) 3 < position a (x i) 3 := r i j s
    rw [u] at p
    exact lt_irrefl _ p
  intro i j u
  exact le_antisymm (le_of_not_gt fun v => e _ _ v u.symm) (le_of_not_gt fun v => e _ _ v u)

/-- Selection for the full ordered insertion at each link configuration. -/
theorem smeared_index (U : GaugeField (N*2)) (r : Regular (fermionLinks U))
    (h : berezin (gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U)) *
        smearedFields N a Z l f U) ≠ 0) :
    ∃ m : Fin k → Field, (∀ j, Z (l j) (m j) ≠ 0) ∧
      ((∑ j, fieldChirality (m j) : ℤ) : ℂ) = latticeIndex (opposite N) (fermionLinks U) := by
  rw [smearedFields,Finset.mul_sum,map_sum] at h
  obtain ⟨x,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mul_smul_comm,map_smul,smul_eq_mul] at p
  exact word_index _ _ r U x (ordered_injective a f hf x
      (right_ne_zero_of_mul (left_ne_zero_of_mul p))) (fun j => Z (l j)) (right_ne_zero_of_mul p)

theorem smeared_zero
    (forbid : ∀ m : Fin k → Field, (∀ j, Z (l j) (m j) ≠ 0) →
      ¬ (4:ℤ) ∣ ∑ j, fieldChirality (m j))
    (U : GaugeField (N*2)) (r : Regular (fermionLinks U))
    (d : ∃ q : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*q) :
    berezin (gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U)) *
        smearedFields N a Z l f U) = 0 := by
  by_contra h
  obtain ⟨m,s,t⟩ := smeared_index a Z l f hf U r h
  obtain ⟨q,u⟩ := d
  apply forbid m s
  refine ⟨q,?_⟩
  exact_mod_cast t.trans u

/-- This includes a sharp cutoff density, a complex weight and a
restriction to any collection of gauge backgrounds. -/
theorem weighted_zero
    (forbid : ∀ m : Fin k → Field, (∀ j, Z (l j) (m j) ≠ 0) →
      ¬ (4:ℤ) ∣ ∑ j, fieldChirality (m j))
    (w : GaugeField (N*2) → ℂ) (support : ∀ U, w U ≠ 0 → Regular (fermionLinks U) ∧
      ∃ q : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*q) :
    (∫ U, w U * berezin (gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U)) *
        smearedFields N a Z l f U) ∂gaugeMeasure (N*2)) = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun U => ?_)
  dsimp only [Pi.zero_apply]
  by_cases h : w U = 0
  · rw [h,zero_mul]
  obtain ⟨r,d⟩ := support U h
  rw [smeared_zero a Z l f hf forbid U r d,mul_zero]

omit hf in
/-- Both gauge laws for the same period and fields. The cutoff and
the upper bound on the sharp radius are fixed before choosing the period,
the coupling, the number of fields, the matrix or the test function. -/
theorem both_cutoffs :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∃ c : SU2 → ℝ, IsCutoff c ∧
      ∀ (M : ℕ+) (a β : ℝ) (Z : Matrix Field Field ℂ) (k : ℕ) (l : Fin k → Field)
        (f : 𝓢(Fin k → Space, ℂ)), TimeOrdered f →
      (∀ m : Fin k → Field, (∀ j, Z (l j) (m j) ≠ 0) → ¬ (4:ℤ) ∣ ∑ j, fieldChirality (m j)) →
      let N := M*2*B
      latticeCorrelation (N:=N) a β c Z l f = 0 ∧
      ∀ t : ℝ, t ≤ ε → ∀ F : GaugeField (N*2) → ℝ,
        let w := (hardSet (N*2) t).indicator (fun U => Real.exp (-F U))
        (∫ U, (w U : ℂ) * berezin (gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U)) *
          smearedFields N a Z l f U) ∂gaugeMeasure (N*2)) = 0 := by
  obtain ⟨B₀,H⟩ := index_multiple
  refine ⟨B₀,fun B b => ?_⟩
  obtain ⟨ε,p,h⟩ := H B b
  obtain ⟨c,hc,s⟩ := Wilson.tiny_cutoff p
  refine ⟨ε,p,c,hc,fun M a β Z k l f g y => ?_⟩
  intro N
  constructor
  · rw [← smeared_expectation a Z l f hc β,expectation]
    apply div_eq_zero_iff.mpr
    left
    exact weighted_zero a Z l f g y (fun U : GaugeField (N*2) => (wilsonWeight β c U : ℂ))
      fun U d => h M _ U (Wilson.plaquettes (c:=c) (β:=β) (fun u r => (s u r).le) U
        (fun z => d (by rw [z,Complex.ofReal_zero])))
  · intro t b F w
    refine weighted_zero a Z l f g y (fun U => (w U : ℂ)) ?_
    intro U e
    have m : U ∈ hardSet (N*2) t := by
      by_contra n
      exact e (by simp [w,n])
    exact h M _ U fun x i j d => ((hard_condition _ _).mp m x i j d).trans b

end
end Paper.Axial
