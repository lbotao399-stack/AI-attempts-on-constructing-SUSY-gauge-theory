import SectorGap.VacEdge
import XuGap.FourGenerators

/-!
# A bounded primitive in the future direction

Raise the frequency by one. This makes the primitive bounded even
at zero momentum. No vector has to be in a generator domain.
-/

noncomputable section
namespace SectorGap.Exterior
open Set Filter Topology XuGap Complex
open scoped InnerProductSpace

def freq (a p : FourMomentum) : ℝ := 1 + max 0 (a.1 * p.1 + ⟪a.2,p.2⟫_ℝ)

def wave (a : FourMomentum) (z : ℂ) (p : FourMomentum) : ℂ :=
  exp (z * (I * freq a p))

def prim (a : FourMomentum) (z : ℂ) (p : FourMomentum) : ℂ :=
  wave a z p / (I * freq a p)

variable (a : FourMomentum)

theorem raised (p) : 1 ≤ freq a p := le_add_of_nonneg_right (le_max_left _ _)

theorem bounded {z : ℂ} (hz : z ∈ upperEdge) (p) : ‖wave a z p‖ ≤ 1 := by
  rw [wave,norm_exp,Real.exp_le_one_iff]
  have n : 0 ≤ freq a p := zero_le_one.trans (raised a p)
  simpa [mul_re,mul_im] using
    (neg_nonpos.mpr (mul_nonneg (show 0 ≤ z.im from hz) n))

theorem wave_symbol {z : ℂ} (hz : z ∈ upperEdge) : BoundedSymbol (wave a z) :=
  ⟨by unfold wave freq; fun_prop,1,bounded a hz⟩

theorem prim_symbol {z : ℂ} (hz : z ∈ upperEdge) : BoundedSymbol (prim a z) := by
  refine ⟨by unfold prim wave freq; fun_prop,1,fun p => ?_⟩
  rw [prim,norm_div,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg
    (zero_le_one.trans (raised a p)),div_le_one (zero_lt_one.trans_le (raised a p))]
  exact (bounded a hz p).trans (raised a p)

theorem prim_deriv (p : FourMomentum) (z : ℂ) :
    HasDerivAt (fun w => prim a w p) (wave a z p) z := by
  have k : I * (freq a p : ℂ) ≠ 0 := mul_ne_zero I_ne_zero
    (ofReal_ne_zero.mpr (zero_lt_one.trans_le (raised a p)).ne')
  simpa only [prim,wave,one_mul,mul_div_cancel_right₀ _ k] using
    (((hasDerivAt_id' z).mul_const (I * (freq a p : ℂ))).cexp.div_const (I * (freq a p : ℂ)))

theorem slope_bound {z w : ℂ} (hz : z ∈ upperEdge) (hw : w ∈ upperEdge) (p) :
    ‖slope (fun x => prim a x p) z w‖ ≤ 1 := by
  by_cases h : w = z
  · simp [h]
  have conv : Convex ℝ upperEdge := convex_halfSpace_im_ge 0
  have est := conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (prim_deriv a p x).hasDerivWithinAt) (fun _ hx => bounded a hx p) hz hw
  rw [slope_def_module,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)),
    mul_one]
  simpa only [one_mul] using est

#print axioms SectorGap.Exterior.raised
#print axioms SectorGap.Exterior.bounded
#print axioms SectorGap.Exterior.wave_symbol
#print axioms SectorGap.Exterior.prim_symbol
#print axioms SectorGap.Exterior.prim_deriv
#print axioms SectorGap.Exterior.slope_bound
end SectorGap.Exterior
