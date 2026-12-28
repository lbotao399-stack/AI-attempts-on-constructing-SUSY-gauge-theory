import Mathlib
namespace XuGap.ActualAuxiliaryScalarSum
noncomputable section
open scoped BigOperators

theorem cover_linear_growth (T:ℕ→ℝ) (h0:1≤T 0)
    (h:∀ n, 2*T n≤T (n+1)) : ∀ n:ℕ, T 0+(n:ℝ)≤T n := by
  intro n
  induction n with
  | zero=>simp
  | succ n ih =>
    push_cast
    have hh:=h n
    nlinarith

/-- Actual scalar exits are paid after root multiplicity, not
iterated as a volume-sized linear multiplier. -/
theorem volume_scalar_budget (c A : ℝ) (hc:0<c) (hA:0≤A)
    (T V e:ℕ→ℝ) (h0:1≤T 0) (hT:∀ n,2*T n≤T (n+1))
    (hV0:∀ n,0≤V n) (hV:∀ n,V n≤A*Real.exp (c*T n/4))
    (N:ℕ) (he:∀ n<N, e n≤2*Real.exp (-c*T n/2)) :
    (∑ n∈Finset.range N,V n*e n)≤
      (2*A*Real.exp (-c*T 0/4))*(1-Real.exp (-c/4))⁻¹ := by
  let q:=Real.exp (-c/4)
  have hq0 : 0≤q := (Real.exp_pos _).le
  have hq : q<1 := by unfold q; rw [←Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  let C:=2*A*Real.exp (-c*T 0/4)
  have hC : 0≤C := by unfold C; positivity
  have hbound (n:ℕ) (hn:n∈Finset.range N):V n*e n≤C*q^n:=by
    have h1 : V n*e n≤V n*(2*Real.exp (-c*T n/2)):=
      mul_le_mul_of_nonneg_left (he n (Finset.mem_range.mp hn)) (hV0 n)
    have hg : -c*T n/4≤-c*(T 0+(n:ℝ))/4 := by
      nlinarith [mul_le_mul_of_nonneg_left (cover_linear_growth T h0 hT n) hc.le]
    calc
      _≤_:=h1
      _≤A*Real.exp (c*T n/4)*(2*Real.exp (-c*T n/2)):=
        mul_le_mul_of_nonneg_right (hV n) (by positivity)
      _=2*A*Real.exp (-c*T n/4):=by
        rw [show A*Real.exp (c*T n/4)*(2*Real.exp (-c*T n/2)) =
          2*A*(Real.exp (c*T n/4)*Real.exp (-c*T n/2)) by ring,←Real.exp_add]
        congr 2
        ring
      _≤2*A*Real.exp (-c*(T 0+(n:ℝ))/4):=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (by positivity)
      _=C*q^n:=by
        unfold C q
        rw [←Real.exp_nat_mul, mul_assoc (2*A),←Real.exp_add]
        congr 2
        ring
  calc
    _≤∑ n∈Finset.range N,C*q^n:=Finset.sum_le_sum hbound
    _=C*(∑ n∈Finset.range N,q^n):=by rw [Finset.mul_sum]
    _≤C*(∑' n:ℕ,q^n):=mul_le_mul_of_nonneg_left
      ((summable_geometric_of_lt_one hq0 hq).sum_le_tsum _ (fun n _=>pow_nonneg hq0 n)) hC
    _=_:=by rw [tsum_geometric_of_lt_one hq0 hq]

#print axioms XuGap.ActualAuxiliaryScalarSum.cover_linear_growth
#print axioms XuGap.ActualAuxiliaryScalarSum.volume_scalar_budget
end
end XuGap.ActualAuxiliaryScalarSum
