import RawTransport

/-!
# Periodicity and coverage in one real coordinate of a uniform mesh
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
variable [NeZero n] {m : ℕ} {s t r : ℝ}

def knot (i : ZMod n) : ℝ := (i.val:ℝ)/n
def window (n : ℕ) (t : ℝ) := smoothTransition (cos (t*(2*π)) - cos ((n:ℝ)⁻¹*(2*π)))
def windowSum (n : ℕ) [NeZero n] (t : ℝ) := ∑ i : ZMod n, window n (t-knot i)
def cellWeight (n : ℕ) [NeZero n] (t : ℝ) := window n t / windowSum n t

theorem knot_cell (i : ZMod n) : 0 ≤ knot i ∧ knot i < 1 :=
  ⟨by unfold knot; positivity, (div_lt_one (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ))).mpr
    (by exact_mod_cast ZMod.val_lt i)⟩

theorem knot_shift {z : ℤ} (i : ZMod n) (e : (z:ZMod n) = i) :
    ∃ k : ℤ, z/(n:ℝ) = knot i + k := by
  have h : ((i.val:ℤ):ZMod n) = (z:ZMod n) := by
    rw [e,Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have a : (z:ℝ) - i.val = (n:ℝ)*k := by exact_mod_cast hk
  refine ⟨k,?_⟩
  unfold knot
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [div_eq_iff hn,add_mul,div_mul_cancel₀ _ hn]
  linarith

theorem knot_add (i j : ZMod n) : ∃ k : ℤ, knot i+knot j = knot (i+j) + k := by
  rw [knot,knot,←add_div]
  simpa using knot_shift (z:=(i.val:ℤ)+j.val) (i+j) (by simp)

theorem window_periodic (n : ℕ) (t : ℝ) (k : ℤ) : window n (t+k) = window n t := by
  rw [window,add_mul,cos_add_int_mul_two_pi]
  rfl

theorem window_smooth (n : ℕ) : ContDiff ℝ ∞ (window n) :=
  smoothTransition.contDiff.comp ((Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)).sub
    contDiff_const)

omit [NeZero n] in
theorem window_positive (h : 2 < n) (z : 0 ≤ t) (e : t < (n:ℝ)⁻¹) :
    0 < window n t := by
  have hn : (2:ℝ) < n := by exact_mod_cast h
  have b : (n:ℝ)⁻¹*(2*π) ≤ π := by rw [inv_mul_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have c := mul_lt_mul_of_pos_right e (by positivity : 0 < 2*π)
  exact smoothTransition.pos_of_pos (sub_pos.mpr
    (strictAntiOn_cos ⟨by positivity,c.le.trans b⟩ ⟨by positivity,b⟩ c))

theorem window_cover (h : 2 < n) (t : ℝ) : 0 < windowSum n t := by
  let z := ⌊t*n⌋
  obtain ⟨k,e⟩ := knot_shift (z:=z) (z:ZMod n) rfl
  have u : 0 ≤ t - (z:ℝ)/n := by
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (Int.floor_le _))
  have v : t - (z:ℝ)/n < (n:ℝ)⁻¹ := by
    rw [←one_div,sub_lt_iff_lt_add,←add_div,lt_div_iff₀ (by positivity),add_comm]
    exact Int.lt_floor_add_one _
  refine sum_pos' (fun _ _ => smoothTransition.nonneg _)
    ⟨(z:ZMod n),mem_univ _,?_⟩
  rw [show t - knot (z:ZMod n) = (t-(z:ℝ)/n) + k by linarith,window_periodic]
  exact window_positive h u v

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.knot_cell
#print axioms XuGap.MagneticGrid.knot_shift
#print axioms XuGap.MagneticGrid.knot_add
#print axioms XuGap.MagneticGrid.window_periodic
#print axioms XuGap.MagneticGrid.window_smooth
#print axioms XuGap.MagneticGrid.window_positive
#print axioms XuGap.MagneticGrid.window_cover
