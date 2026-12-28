import ModeChord
import KernelSum

/-!
# First and centered second differences of the smooth symbol
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open scoped ComplexConjugate

theorem phase_bound (m : ℕ) (f : Index → ℂ) (L : SpinOp) (h : HasSum (fun z => f z • KOp m z) L)
    {c : ℝ} (p : 0 ≤ c) (b : ∀ z, ‖f z‖ ≤ c*(1+indexLength z)^2) :
    ‖L‖ ≤ c*secondMoment := by
  have a : Summable (absoluteWeight m) := KOp_weighted_summable m 2
  have e (z : Index) : ‖f z • KOp m z‖ ≤ c*absoluteWeight m z := by
    refine (norm_smul_le (f z) (KOp m z)).trans ?_
    refine (mul_le_mul_of_nonneg_right (b z) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weight_dominates m z) p
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e (a.mul_left c)
  rw [←h.tsum_eq]
  refine (norm_tsum_le_tsum_norm s).trans ((s.tsum_le_tsum e (a.mul_left c)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (KOp_weighted_uniform m 2) p

theorem symbol_series (m : ℕ) (k : FlatSite n) :
    HasSum (fun z => character k (shiftResidue n z) • KOp m z) (flatSymbol m k) :=
  series_operator k m

theorem phase_sub (m : ℕ) (f g : Index → ℂ) {A B : SpinOp}
    (a : HasSum (fun z => f z • KOp m z) A) (b : HasSum (fun z => g z • KOp m z) B) :
    HasSum (fun z => (f z-g z) • KOp m z) (A-B) := by
  convert a.sub b using 1
  funext z
  exact sub_smul (f z) (g z) (KOp m z)

theorem phase_add (m : ℕ) (f g : Index → ℂ) {A B : SpinOp}
    (a : HasSum (fun z => f z • KOp m z) A) (b : HasSum (fun z => g z • KOp m z) B) :
    HasSum (fun z => (f z+g z) • KOp m z) (A+B) := by
  convert a.add b using 1
  funext z
  exact add_smul (f z) (g z) (KOp m z)

theorem symbol_pair (m : ℕ) (k q : FlatSite n) :
    HasSum (fun z => (character k (shiftResidue n z)-character q (shiftResidue n z)) • KOp m z)
      (flatSymbol m k-flatSymbol m q) :=
  phase_sub m (fun z => character k (shiftResidue n z)) (fun z => character q (shiftResidue n z))
    (symbol_series m k) (symbol_series m q)

theorem flat_step (m : ℕ) (k : FlatSite n) (i : Fin 4) :
    ‖flatSymbol m k-flatSymbol m (k+coordinateStep i)‖ ≤ 8*(n:ℝ)⁻¹*secondMoment := by
  refine phase_bound m (fun z => character k (shiftResidue n z) -
    character (k+coordinateStep i) (shiftResidue n z)) _ ?_ (by positivity) (fun z => ?_)
  · exact symbol_pair m _ _
  dsimp only
  rw [char_first,←mul_one_sub _ _,norm_mul,character_norm,one_mul,norm_sub_rev]
  have l := index_nonneg z
  refine (index_chord n z i).trans ?_
  exact mul_le_mul_of_nonneg_left (by nlinarith only [l,sq_nonneg (indexLength z)]) (by positivity)

theorem symbol_back (m : ℕ) (k : FlatSite n) (i : Fin 4) :
    ‖flatSymbol m k-flatSymbol m (k-coordinateStep i)‖ ≤ 8*(n:ℝ)⁻¹*secondMoment := by
  have a := flat_step m (k-coordinateStep i) i
  rw [sub_add_cancel] at a
  rw [norm_sub_rev]
  exact a

theorem flat_center (m : ℕ) (k : FlatSite n) (i : Fin 4) :
    ‖(flatSymbol m k-flatSymbol m (k+coordinateStep i))+
      (flatSymbol m k-flatSymbol m (k-coordinateStep i))‖ ≤ (8*(n:ℝ)⁻¹)^2*secondMoment := by
  refine phase_bound m (fun z => (character k (shiftResidue n z) -
    character (k+coordinateStep i) (shiftResidue n z)) + (character k (shiftResidue n z) -
    character (k-coordinateStep i) (shiftResidue n z))) _ ?_ (by positivity) (fun z => ?_)
  · exact phase_add m (fun z => character k (shiftResidue n z)-
      character (k+coordinateStep i) (shiftResidue n z)) (fun z => character k (shiftResidue n z)-
      character (k-coordinateStep i) (shiftResidue n z)) (symbol_pair m k _) (symbol_pair m k _)
  dsimp only
  rw [center_chord,norm_mul,character_norm,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (index_chord n z i) _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.phase_bound
#print axioms XuGap.MagneticGrid.symbol_series
#print axioms XuGap.MagneticGrid.phase_sub
#print axioms XuGap.MagneticGrid.phase_add
#print axioms XuGap.MagneticGrid.symbol_pair
#print axioms XuGap.MagneticGrid.flat_step
#print axioms XuGap.MagneticGrid.symbol_back
#print axioms XuGap.MagneticGrid.flat_center
