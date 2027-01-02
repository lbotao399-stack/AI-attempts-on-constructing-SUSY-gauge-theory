import PairSquares
import PairDiagonal
import PhysicalPair

/-! # Colour sum of the two-point identity on distinct sites

The connected combination is formed before averaging the link field.
The massless vacuum amplitude may vanish.
-/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
    (V : GaugeField (N*2))
include hu

theorem single_chiral_sum (s : Lattice N × Bool) :
    amplitude cut U (latticeField s.1 V (.bilinear s.2)) =
      2 * ∑ a : Fin 3, fiber cut U (colourPair (s,a)) / sigmaConstant N := by
  have h := separated_amplitude cut U hu V (fun _ : Fin 1 => s)
    (fun _ _ _ => Subsingleton.elim _ _)
  simpa only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one,pow_one,
    signedPair_colours,map_sum,Finset.sum_div] using h

theorem double_chiral_sum (s t : Lattice N × Bool) (hd : s.1 ≠ t.1) :
    amplitude cut U (latticeField s.1 V (.bilinear s.2) * latticeField t.1 V (.bilinear t.2)) =
      4 * ∑ a : Fin 3, ∑ b : Fin 3,
        fiber cut U (colourPair (s,a) * colourPair (t,b)) / sigmaConstant N := by
  let v : Fin 2 → Lattice N × Bool := ![s,t]
  have hv : Function.Injective (fun i => (v i).1) := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hd e).elim
    · exact (hd e.symm).elim
    · rfl
  have h := separated_amplitude cut U hu V v hv
  rw [show (2:ℂ)^2 = 4 by norm_num] at h
  have e : amplitude cut U (latticeField s.1 V (.bilinear s.2) *
      latticeField t.1 V (.bilinear t.2)) =
      4 * (fiber cut U (signedPair s * signedPair t) / sigmaConstant N) := by
    simpa only [List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one] using! h
  rw [e,signedPair_colours,signedPair_colours,Finset.sum_mul]
  congr 1
  simp only [Finset.mul_sum,map_sum,Finset.sum_div]

theorem physical_colour_squares (p q : (Lattice N × Bool) × Fin 3)
    (hd : p.1.1 ≠ q.1.1) :
    (fiber cut U (colourPair p) / sigmaConstant N) *
      (fiber cut U (colourPair q) / sigmaConstant N) -
      gluinoIntegral cut U 0 0 * (fiber cut U (colourPair p * colourPair q) / sigmaConstant N) =
    (if p.1.2 = q.1.2 then (1:ℂ) else -1) *
      ((‖amplitude cut U (gen (colourLeft p) * gen (colourLeft q))‖ ^ 2 +
        ‖amplitude cut U (gen (colourLeft p) * gen (colourRight q))‖ ^ 2 : ℝ) : ℂ) := by
  have h := fiber_pair_squares cut U hu [] p q
  simp only [List.map_nil,List.prod_nil,one_mul] at h
  rw [fiber_vacuum_eq cut U hu,
    physical_pair cut U hu (colourLeft p) (colourLeft q) hd,
    physical_pair cut U hu (colourLeft p) (colourRight q) hd] at h
  exact h

theorem physical_chiral_squares (s t : Lattice N × Bool) (hd : s.1 ≠ t.1) :
    amplitude cut U (latticeField s.1 V (.bilinear s.2)) *
      amplitude cut U (latticeField t.1 V (.bilinear t.2)) -
    gluinoIntegral cut U 0 0 * amplitude cut U
      (latticeField s.1 V (.bilinear s.2) * latticeField t.1 V (.bilinear t.2)) =
    4 * (if s.2 = t.2 then (1:ℂ) else -1) *
      ((∑ a : Fin 3, ∑ b : Fin 3,
        (‖amplitude cut U (gen (colourLeft (s,a)) * gen (colourLeft (t,b)))‖ ^ 2 +
          ‖amplitude cut U (gen (colourLeft (s,a)) * gen (colourRight (t,b)))‖ ^ 2) : ℝ) : ℂ) := by
  rw [single_chiral_sum cut U hu V s,single_chiral_sum cut U hu V t,
    double_chiral_sum cut U hu V s t hd, mul_mul_mul_comm,
    show (2:ℂ)*2 = 4 by norm_num,← mul_assoc (gluinoIntegral _ _ _ _),mul_comm _ (4:ℂ),
    mul_assoc (4:ℂ) (gluinoIntegral _ _ _ _),← mul_sub,mul_assoc (4:ℂ)]
  congr 1
  rw [Finset.sum_mul]
  simp_rw [Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    physical_colour_squares cut U hu (s,a) (t,b) hd

end
end Paper.Occupied
