import XuGap.MeasuredMatch

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Fixed exterior bras, including all signed pairs

Continuous extension only enters through the original raw span.
The right induction prepends one constant row to the remaining
ordered list and leaves its occurrence order unchanged.
-/

variable {r : XuGap.ActualU1FiniteRegulator} {W : Family r}

theorem FiniteReading.fixed_tail (w : FiniteReading r W) (a : Bra r.slots)
    (l : List (Test r.slots)) : RawSum r (fun U => W U (a * letters l)) := by
  induction a using CliffordAlgebra.right_induction generalizing l with
  | algebraMap c =>
    let s : List (SourceRow r) := l.map (fun u _ => u)
    have t : ∀ f ∈ s, Covered r f := by
      intro f h
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
      exact continuous_covered _ continuous_const
    have p (U : r.gaugeConfig) : atLinks s U = l := by
      simp [s,atLinks,Function.comp_def]
    have g := (w (request s) (request_domain t)).scale c
    simpa only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
      smul_eq_mul,density_letters,p] using g
  | add a b ih jh =>
    simp only [add_mul,map_add]
    exact .add (ih l) (jh l)
  | mul_ι u a ih =>
    change RawSum r (fun U => W U (a * gen u * letters l))
    simp only [mul_assoc,← letters_cons]
    exact ih (u::l)

theorem FiniteReading.fixed (w : FiniteReading r W) (a : Bra r.slots) :
    RawSum r (fun U => W U a) := by
  have t : letters ([] : List (Test r.slots)) = 1 := rfl
  simpa only [t,mul_one] using w.fixed_tail a []

variable (r)

def pairWeight (a : List (Line r.geometry.n)) (U : r.gaugeConfig) : ℝ :=
  gaugeDensity r.beta U / partition r * pairedValue U a

theorem pair_weight_real (a : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    (pairWeight r a U : ℂ) = weighted r original U (pairedBra a) := by
  rw [weighted_apply,scalarWeight,actual_partition,pairWeight,Complex.ofReal_mul,Complex.ofReal_div]
  by_cases h : gaugeDensity r.beta U = 0
  · simp only [h,Complex.ofReal_zero,zero_div,zero_mul]
  rw [value_cast r.geometry.even h]

theorem pair_sum (a : List (Line r.geometry.n)) :
    RawSum r (fun U => (pairWeight r a U : ℂ)) := by
  simp only [pair_weight_real]
  exact (original_reading r).fixed _

#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.fixed_tail
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.fixed
#print axioms XuGap.OriginalMeasure.Occupied.pair_weight_real
#print axioms XuGap.OriginalMeasure.Occupied.pair_sum

end XuGap.OriginalMeasure.Occupied
