import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace XuGap.ActualAuxiliaryMatching
open scoped Topology

/-- Pair(4), Functional(1): change of a compensated scalar by a uniformly
bounded amount, without changing the bare partition or any source. -/
theorem compensate_scalar_change (Z u v B c C : ℝ)
    (hc : 0 < c) (hl : c ≤ Real.exp (-u) * Z)
    (hu : Real.exp (-u) * Z ≤ C) (h : |u-v| ≤ B) :
    Real.exp (-B)*c ≤ Real.exp (-v)*Z ∧
    Real.exp (-v)*Z ≤ Real.exp B*C := by
  have hz : 0 ≤ Real.exp (-u)*Z := by linarith
  have hC : 0 ≤ C := by linarith
  have h₁ : -B ≤ u-v := (abs_le.mp h).1
  have h₂ : u-v ≤ B := (abs_le.mp h).2
  have he : Real.exp (-v)*Z = Real.exp (u-v)*(Real.exp (-u)*Z) := by
    rw [←mul_assoc, ←Real.exp_add]
    congr 2; ring
  rw [he]
  constructor
  · exact mul_le_mul (Real.exp_le_exp.mpr h₁) hl hc.le (Real.exp_pos _).le
  · exact mul_le_mul (Real.exp_le_exp.mpr h₂) hu hz (Real.exp_pos _).le

/-- Pair(4): the same scalar compensation cancels exactly in the ratio.
The lower numerator is from the charged patch, not its vacuum amplitude. -/
theorem pair_ratio_bound (Z N u c C d : ℝ) (hc : 0<c)
    (hl : c ≤ Real.exp (-u)*Z) (hu : Real.exp (-u)*Z ≤ C)
    (hd : 0<d) (hn : d ≤ Real.exp (-u)*N) :
    0 < Z ∧ d/C ≤ N/Z := by
  have hz : 0 < Real.exp (-u)*Z := lt_of_lt_of_le hc hl
  have hz0 : 0 < Z := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hz
  have hC : 0 < C := hz.trans_le hu
  refine ⟨hz0,?_⟩
  apply (div_le_div_iff₀ hC hz0).2
  have hn0 : 0 ≤ N := le_of_lt ((mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hd.trans_le hn))
  have hprod : d*(Real.exp (-u)*Z) ≤ Real.exp (-u)*N*C :=
    (mul_le_mul_of_nonneg_left hu hd.le).trans (mul_le_mul_of_nonneg_right hn hC.le)
  apply (mul_le_mul_left (Real.exp_pos (-u))).mp
  calc
    Real.exp (-u)*(d*Z) = d*(Real.exp (-u)*Z) := by ring
    _ ≤ Real.exp (-u)*N*C := hprod
    _ = Real.exp (-u)*(N*C) := by ring

/-- Functional(7): undivided equation error and high remainder before
normalization. Both are in the same compensated scalar units. -/
theorem undivided_error_bound (z c e₁ e₂ : ℝ) (R E : ℂ)
    (hc : 0<c) (hz : c≤z) (hr : ‖R‖≤e₁) (he : ‖E‖≤e₂) :
    ‖(R+E)/(z:ℂ)‖ ≤ (e₁+e₂)/c := by
  have hz0 : 0<z := hc.trans_le hz
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
  have hsum : ‖R+E‖ ≤ e₁+e₂ := (norm_add_le _ _).trans (add_le_add hr he)
  apply (div_le_div_iff₀ hz0 hc).2
  exact (mul_le_mul_of_nonneg_right hsum hc.le).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _ |>.trans hsum))

/-- Nonvanishing(8)-(10): finite-dimensional bounded complement and
strict Ward exactness eliminate the common scalar coefficient.
The complement map is a separate algebraic input, not equality of ξ. -/
theorem invariant_common_coefficient {V U W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (q : V →L[ℂ] U) (primitive : W →L[ℂ] V) (R : U →L[ℂ] V)
    (m : V →L[ℂ] ℂ) (hWard : ∀ y, m (primitive y)=0)
    (hSplit : ∀ x, ∃ y, x=primitive y+R (q x))
    (xi xiP : ℂ)
    (h : ∀ ε:ℝ, 0<ε → ∃ x:V, ‖xiP-xi-m x‖≤ε ∧ ‖q x‖≤ε) :
    xi=xiP := by
  by_contra hne
  have hn : 0 < ‖xiP-xi‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
  let K : ℝ := 1+‖m‖*‖R‖
  have hK : 0<K := by dsimp [K]; positivity
  let ε := ‖xiP-xi‖/(2*K)
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨x,hx,hqx⟩ := h ε hε
  obtain ⟨y,hy⟩ := hSplit x
  have hm : m x = m (R (q x)) := by
    calc
      m x = m (primitive y+R (q x)) := congrArg m hy
      _ = m (R (q x)) := by rw [map_add, hWard, zero_add]
  have hmx : ‖m x‖ ≤ ‖m‖*‖R‖*ε := by
    rw [hm]
    calc
      ‖m (R (q x))‖ ≤ ‖m‖*‖R (q x)‖ := m.le_opNorm _
      _ ≤ ‖m‖*(‖R‖*‖q x‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖m‖*(‖R‖*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqx (norm_nonneg _)) (norm_nonneg _)
      _ = ‖m‖*‖R‖*ε := by ring
  have hadd : xiP-xi=(xiP-xi-m x)+m x := by ring
  have hbound : ‖xiP-xi‖≤K*ε := by
    calc
      ‖xiP-xi‖ = ‖(xiP-xi-m x)+m x‖ := congrArg norm hadd
      _ ≤ ‖xiP-xi-m x‖+‖m x‖ := norm_add_le _ _
      _ ≤ ε+‖m‖*‖R‖*ε := add_le_add hx hmx
      _ = K*ε := by dsimp [K]; ring
  have hhalf : K*ε=‖xiP-xi‖/2 := by
    dsimp [ε]
    field_simp
    ring
  rw [hhalf] at hbound
  linarith

/-- The complement used in Nonvanishing is constructed from the actual
finite-dimensional q map and the Ring exactness inclusion. No bounded
inverse hypothesis beyond finite dimension remains. -/
theorem finite_dimensional_split {V U W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (q : V →L[ℂ] U) (primitive : W →L[ℂ] V)
    (hExact : LinearMap.ker q.toLinearMap ≤ LinearMap.range primitive.toLinearMap) :
    ∃ R : U →L[ℂ] V, ∀ x, ∃ y, x=primitive y+R (q x) := by
  let q₀ := q.toLinearMap
  obtain ⟨s,hs⟩ := q₀.rangeRestrict.exists_rightInverse_of_surjective q₀.range_rangeRestrict
  obtain ⟨p,hp⟩ := (LinearMap.range q₀).subtype.exists_leftInverse_of_injective
    (LinearMap.range q₀).ker_subtype
  let R : U →L[ℂ] V := (s.comp p).toContinuousLinearMap
  refine ⟨R,?_⟩
  intro x
  have hp' : p (q₀ x)=q₀.rangeRestrict x := LinearMap.congr_fun hp (q₀.rangeRestrict x)
  have hq : q (R (q x))=q x := by
    change q₀ (s (p (q₀ x)))=q₀ x
    rw [hp']
    exact congrArg Subtype.val (LinearMap.congr_fun hs (q₀.rangeRestrict x))
  have hk : x-R (q x) ∈ LinearMap.ker q.toLinearMap := by
    apply LinearMap.mem_ker.mpr
    change q (x-R (q x))=0
    rw [map_sub, hq, sub_self]
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp (hExact hk)
  refine ⟨y,?_⟩
  change primitive y=x-R (q x) at hy
  rw [hy]
  abel

theorem invariant_common_coefficient_finite {V U W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (q : V →L[ℂ] U) (primitive : W →L[ℂ] V)
    (m : V →L[ℂ] ℂ) (hWard : ∀ y,m (primitive y)=0)
    (hExact : LinearMap.ker q.toLinearMap ≤ LinearMap.range primitive.toLinearMap)
    (xi xiP : ℂ)
    (h : ∀ ε:ℝ, 0<ε → ∃ x:V, ‖xiP-xi-m x‖≤ε ∧ ‖q x‖≤ε) :
    xi=xiP := by
  obtain ⟨R,hR⟩ := finite_dimensional_split q primitive hExact
  exact invariant_common_coefficient q primitive R m hWard hR xi xiP h

end XuGap.ActualAuxiliaryMatching
#print axioms XuGap.ActualAuxiliaryMatching.compensate_scalar_change
#print axioms XuGap.ActualAuxiliaryMatching.pair_ratio_bound
#print axioms XuGap.ActualAuxiliaryMatching.undivided_error_bound
#print axioms XuGap.ActualAuxiliaryMatching.invariant_common_coefficient

#print axioms XuGap.ActualAuxiliaryMatching.finite_dimensional_split
#print axioms XuGap.ActualAuxiliaryMatching.invariant_common_coefficient_finite
