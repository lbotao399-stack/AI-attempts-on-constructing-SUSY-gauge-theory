import OriginalGroupedCharge851
import Mathlib.Analysis.Real.Sqrt

/-! The actual four paired source factors occur after quaternionic minor
grouping and Hölder on the same original gauge law. Prove their uniform
index-sector sum, with the actual two-sign source integrals as inputs. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace Overlap.SeaMass.GroupedCharge

def root4 (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem root4_nonneg (x : ℝ) : 0 ≤ root4 x := Real.sqrt_nonneg _

theorem root4_mono {x y : ℝ} (h : x ≤ y) : root4 x ≤ root4 y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem root4_mul {x y : ℝ} (hx : 0 ≤ x) : root4 (x*y) = root4 x * root4 y := by
  unfold root4
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

theorem sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x/2) := by
  rw [show Real.exp x = Real.exp (x/2) * Real.exp (x/2) by
    rw [← Real.exp_add]; congr 1; ring]
  exact Real.sqrt_mul_self (Real.exp_pos _).le

theorem root4_exp (x : ℝ) : root4 (Real.exp x) = Real.exp (x/4) := by
  unfold root4
  rw [sqrt_exp_half, sqrt_exp_half]
  congr 1
  ring

theorem four_source_bound (q a b c d t : ℝ) (A B D E C1 C2 C3 C4 : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hc1 : 0 ≤ C1) (hc2 : 0 ≤ C2) (hc3 : 0 ≤ C3) (hc4 : 0 ≤ C4)
    (ha : A ≤ Real.exp (-t*|q-a|)*C1) (hb : B ≤ Real.exp (-t*|q+b|)*C2)
    (hd : D ≤ Real.exp (-t*|q-c|)*C3) (he : E ≤ Real.exp (-t*|q+d|)*C4) :
    root4 (A*B*D*E)
      ≤ root4 (C1*C2*C3*C4) * Real.exp (-t*imbalanceCost q a b c d/4) := by
  apply le_trans (root4_mono (mul_le_mul
    (mul_le_mul (mul_le_mul ha hb hB (by positivity)) hd hD (by positivity))
    he hE (by positivity)))
  rw [show
      Real.exp (-t*|q-a|)*C1 * (Real.exp (-t*|q+b|)*C2) *
        (Real.exp (-t*|q-c|)*C3) * (Real.exp (-t*|q+d|)*C4) =
      (C1*C2*C3*C4) *
        (Real.exp (-t*|q-a|)*Real.exp (-t*|q+b|)*
          Real.exp (-t*|q-c|)*Real.exp (-t*|q+d|)) by ring]
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  rw [root4_mul (by positivity), root4_exp]
  apply le_of_eq
  apply congrArg (fun x : ℝ => root4 (C1*C2*C3*C4) * Real.exp x)
  unfold imbalanceCost
  ring

/-- Charges of the complete positive sources on S+, S-, Sᶜ+, Sᶜ-. -/
def pairedCharge (a b c d : ℝ) : Fin 4 → ℝ :=
  ![a, -b, c, -d]

section ActualSource
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (Q : Ω → ℤ) (P : Fin 4 → Ω → ℝ) (Z : ℝ)

theorem sector_nonneg (q : ℤ) (j : Fin 4)
    (hZ : 0 < Z) (hP : ∀ U, 0 ≤ P j U) :
    0 ≤ sectorSource μ Q (P j) Z q := by
  apply div_nonneg _ hZ.le
  apply integral_nonneg
  intro U
  change 0 ≤ (if Q U = q then P j U else 0)
  by_cases h : Q U = q
  · simpa [h] using hP U
  · simp [h]

/-- Same original normalization, one finite roster of actual sectors.
V(q) denotes its sector contribution after the literal grouped
Pfaffian minor majorant and Hölder. K is the remaining row cost
after using the physical M scale, not a separately normalized law. -/
theorem grouped_actual_four_sector_sources
    (S : Finset ℤ) (V : ℤ → ℝ) (C : Fin 4 → ℝ)
    (a b c d r t K : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : a+b+c+d=2*r) (ht : 1 ≤ t)
    (hK : 0 ≤ K) (hZ : 0 < Z) (hC : ∀ j, 0 ≤ C j)
    (hP : ∀ j U, 0 ≤ P j U)
    (hI : ∀ j q, Integrable (fun U => if Q U = q then P j U else 0) μ)
    (hpos : ∀ j, Integrable (fun U => P j U *
      Real.exp (t*((Q U:ℝ)-pairedCharge a b c d j))) μ)
    (hneg : ∀ j, Integrable (fun U => P j U *
      Real.exp ((-t)*((Q U:ℝ)-pairedCharge a b c d j))) μ)
    (hp : ∀ j, signedSource μ Q (P j) Z (pairedCharge a b c d j) t ≤ C j)
    (hn : ∀ j, signedSource μ Q (P j) Z (pairedCharge a b c d j) (-t) ≤ C j)
    (hHolder : ∀ q ∈ S, V q ≤ K*Real.exp (t*r/2) *
      root4 (sectorSource μ Q (P 0) Z q * sectorSource μ Q (P 1) Z q *
        sectorSource μ Q (P 2) Z q * sectorSource μ Q (P 3) Z q)) :
    (∑ q ∈ S, V q) ≤
      K * root4 (C 0*C 1*C 2*C 3) *
        (Real.exp r * ∑' q : ℤ, Real.exp (-|(q:ℝ)|)) := by
  have hs (q : ℤ) (j : Fin 4) :=
    sector_absolute_charge μ Q (P j) Z q (pairedCharge a b c d j) t (C j)
      hZ (by linarith) (hP j) (hI j q) (hpos j) (hneg j) (hp j) (hn j)
  have hnon (q : ℤ) (j : Fin 4) := sector_nonneg μ Q P Z q j hZ (hP j)
  have hf (q : ℤ) :
      root4 (sectorSource μ Q (P 0) Z q * sectorSource μ Q (P 1) Z q *
        sectorSource μ Q (P 2) Z q * sectorSource μ Q (P 3) Z q)
        ≤ root4 (C 0*C 1*C 2*C 3) *
            Real.exp (-t*imbalanceCost (q:ℝ) a b c d/4) := by
    apply four_source_bound (q:ℝ) a b c d t _ _ _ _ _ _ _ _
      (hnon q 0) (hnon q 1) (hnon q 2) (hnon q 3) (hC 0) (hC 1) (hC 2) (hC 3)
    · simpa [pairedCharge] using hs q 0
    · simpa [pairedCharge, sub_neg_eq_add] using hs q 1
    · simpa [pairedCharge] using hs q 2
    · simpa [pairedCharge, sub_neg_eq_add] using hs q 3
  calc
    _ ≤ ∑ q ∈ S, K * root4 (C 0*C 1*C 2*C 3) *
      Real.exp (t*r/2-t*imbalanceCost (q:ℝ) a b c d/4) := by
      apply Finset.sum_le_sum
      intro q hq
      refine (hHolder q hq).trans ?_
      calc
        _ ≤ K*Real.exp (t*r/2) * (root4 (C 0*C 1*C 2*C 3) *
            Real.exp (-t*imbalanceCost (q:ℝ) a b c d/4)) :=
          mul_le_mul_of_nonneg_left (hf q) (by positivity)
        _ = _ := by
          rw [show t*r/2-t*imbalanceCost (q:ℝ) a b c d/4 =
            t*r/2 + (-t*imbalanceCost (q:ℝ) a b c d/4) by ring, Real.exp_add]
          ring
    _ = K * root4 (C 0*C 1*C 2*C 3) *
      ∑ q ∈ S, Real.exp (t*r/2-t*imbalanceCost (q:ℝ) a b c d/4) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (grouped_sector_sum S a b c d r t ha hb hc hd hr ht)
      (mul_nonneg hK (root4_nonneg _))

end ActualSource

#print axioms Overlap.SeaMass.GroupedCharge.root4
#print axioms Overlap.SeaMass.GroupedCharge.root4_mono
#print axioms Overlap.SeaMass.GroupedCharge.root4_mul
#print axioms Overlap.SeaMass.GroupedCharge.root4_exp
#print axioms Overlap.SeaMass.GroupedCharge.four_source_bound
#print axioms Overlap.SeaMass.GroupedCharge.sector_nonneg
#print axioms Overlap.SeaMass.GroupedCharge.grouped_actual_four_sector_sources

end Overlap.SeaMass.GroupedCharge
