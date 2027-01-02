import ChiralSquares

/-! # The colour-summed two-point function at index divisible by four

At separated sites the contact term vanishes. The identity is pointwise
and still holds in sectors in which the massless partition integrand is zero.
-/
namespace Paper.Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
    {k : ℤ} (hk : latticeIndex cut U = 4*k) (V : GaugeField (N*2))
include hu

theorem double_chiral_nonneg (s t : Lattice N × Bool) (hd : s.1 ≠ t.1) :
    0 ≤ amplitude cut U (latticeField s.1 V (.bilinear s.2) *
      latticeField t.1 V (.bilinear t.2)) := by
  rw [double_chiral_sum cut U hu V s t hd]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
    colour_product_nonneg cut U hu [(s,a),(t,b)]

include hk

theorem single_chiral_zero (s : Lattice N × Bool) :
    amplitude cut U (latticeField s.1 V (.bilinear s.2)) = 0 := by
  have h := physical_odd_bilinears cut U hu hk V [s] (by simp) (by simp)
  rw [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  exact (mul_eq_zero.mp ((physical_reading cut U hu _).trans h)).resolve_right mass_ne

theorem physical_index_squares (s t : Lattice N × Bool) (hd : s.1 ≠ t.1) :
    4 * (∑ a : Fin 3, ∑ b : Fin 3,
      (‖amplitude cut U (gen (colourLeft (s,a)) * gen (colourLeft (t,b)))‖ ^ 2 +
        ‖amplitude cut U (gen (colourLeft (s,a)) * gen (colourRight (t,b)))‖ ^ 2)) =
    ‖gluinoIntegral cut U 0 0‖ * ‖amplitude cut U
      (latticeField s.1 V (.bilinear s.2) * latticeField t.1 V (.bilinear t.2))‖ := by
  have h := physical_chiral_squares cut U hu V s t hd
  rw [single_chiral_zero cut U hu hk V s,zero_mul,zero_sub] at h
  have hn := congrArg norm h.symm
  have e : ‖if s.2 = t.2 then (1:ℂ) else -1‖ = 1 := by split <;> simp
  rw [norm_mul,norm_mul,e,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_neg,norm_mul] at hn
  norm_num at hn
  exact hn

end
end Paper.Occupied
