import FrozenLog.Local
import FrozenLog.Pair

/-! Choose the cutoff width and then the coupling band. The strict slack gives equality of smooth germs on every pair with the stated original chord bound. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {U V : SU2} {c t D : ℝ}

def ceiling (D : ℝ) := 1 + (1+2*width)*D

theorem larger (hd : 0 ≤ D) : D < ceiling D ∧ 2*width*D < ceiling D := by
  unfold ceiling
  constructor <;> nlinarith [width_nn]

def delay (c : ℝ) := min (inner/(2*c)) (sheet/c)

theorem delay_pos (hc : 0 < c) : 0 < delay c :=
  lt_min (div_pos inner_pos (by positivity)) (div_pos sheet_pos hc)

theorem small (hc : 0 < c) (h : t ≤ delay c) :
    2*(c*t) ≤ inner ∧ c*t ≤ sheet := by
  obtain ⟨u,v⟩ := le_min_iff.mp h
  rw [le_div_iff₀ (by positivity : 0 < 2*c)] at u
  rw [le_div_iff₀ hc] at v
  exact ⟨by linarith,by linarith⟩

variable (p : Profile) (hc : 0 < c) (ht : 0 < t) (s : t ≤ delay c)

include hc ht s in
theorem agrees (h : chord U < c*t) (b : 2*width*chord U < c*t) :
    frozen p c t (fundamental U) = logarithm (fundamental U) := by
  have sh := (small hc s).2
  have u : chord U ≤ 2*sheet := by linarith [sheet_pos]
  have e := (chord_log u).trans (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (by norm_num) width_nn) (Real.sqrt_nonneg _)) b.le 2)
  rw [radial_eq p hc ht (small hc s).1 u,radial_inside p ht hc e]

include hc ht s in
theorem germ (hd : 0 ≤ D) (w : ceiling D ≤ c) (h : chord (U*V⁻¹) ≤ D*t) :
    (fun z : SU2 × SU2 => relative p c t z.1 z.2) =ᶠ[𝓝 (U,V)]
      (fun z => logarithm (fundamental (z.1*z.2⁻¹))) := by
  have a : Continuous (fun z : SU2 × SU2 => chord (z.1*z.2⁻¹)) :=
    chord_cont.comp (continuous_fst.mul continuous_snd.inv)
  have k : chord (U*V⁻¹) < c*t := h.trans_lt
    (mul_lt_mul_of_pos_right ((larger hd).1.trans_le w) ht)
  have b : 2*width*chord (U*V⁻¹) < c*t := by
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) width_nn)).trans_lt ?_
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right ((larger hd).2.trans_le w) ht
  filter_upwards [(a.tendsto (U,V)).eventually (gt_mem_nhds k),
    ((a.const_mul (2*width)).tendsto (U,V)).eventually (gt_mem_nhds b)] with z hz hu
  exact agrees p hc ht s hz hu

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.ceiling
#print axioms XuGap.FrozenLog.larger
#print axioms XuGap.FrozenLog.delay
#print axioms XuGap.FrozenLog.delay_pos
#print axioms XuGap.FrozenLog.small
#print axioms XuGap.FrozenLog.agrees
#print axioms XuGap.FrozenLog.germ
