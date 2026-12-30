import Mathlib
noncomputable section
open scoped BigOperators
namespace ActualGeometricMassNodes432

def q : ℝ := 1/2

def halfProduct (n:ℕ) : ℝ := ∏ i ∈ Finset.range n, (1-q^(i+1))
def tailProduct (n:ℕ) : ℝ := ∏ i ∈ Finset.range n, (1-q^(i+2))

theorem q_nonneg : 0≤q := by norm_num [q]
theorem q_le_one : q≤1 := by norm_num [q]
theorem pow_le_one (n:ℕ) : q^n≤1 := by exact pow_le_one₀ q_nonneg q_le_one

theorem tail_floor (n:ℕ) : 1/2+q^(n+1)≤tailProduct n := by
 induction n with
 | zero => norm_num [tailProduct,q]
 | succ n ih =>
   rw [tailProduct,Finset.prod_range_succ]
   change 1/2+q^(n+2)≤tailProduct n*(1-q^(n+2))
   have h0:0≤1-q^(n+2):=sub_nonneg.mpr (pow_le_one _)
   apply le_trans _ (mul_le_mul_of_nonneg_right ih h0)
   have hq: q^(n+2)=q^(n+1)/2 := by rw [show n+2=(n+1)+1 by omega,pow_succ]; norm_num [q]; ring
   have hpow:q^(n+1)≤1/2:=by rw [pow_succ]; simpa [q] using (show q^n * (1/2:ℝ) ≤ 1/2 by nlinarith [pow_le_one n])
   rw [hq]
   nlinarith [mul_nonneg (show 0≤q^(n+1) from pow_nonneg q_nonneg _) (sub_nonneg.mpr hpow)]

theorem half_split (n:ℕ): halfProduct (n+1) = (1-q)*tailProduct n:=by
 unfold halfProduct tailProduct
 rw [Finset.prod_range_succ']
 simp only [zero_add,pow_one]
 rw [mul_comm]

theorem half_floor (n:ℕ):1/4≤halfProduct n:=by
 cases n with
 | zero => norm_num [halfProduct]
 | succ n =>
   rw [half_split]
   have h:=tail_floor n
   have hp:0≤q^(n+1):=pow_nonneg q_nonneg _
   have htail:(1/2:ℝ)≤tailProduct n:=by linarith
   norm_num [q]
   linarith

/-- Exact absolute endpoint coefficient after separating the two positive
geometric sides of the Lagrange product. -/
def geometricEndpointAbs (j r:ℕ) : ℝ :=
 q^(r*(r+1)/2)/(halfProduct j*halfProduct r)

theorem triangular_ge (r:ℕ): r≤r*(r+1)/2 := by
 by_cases hr:r=0
 · simp [hr]
 · have h:=Nat.mul_le_mul_left r (show 2≤r+1 by omega)
   omega

theorem geom_coeff_bound (j r:ℕ):geometricEndpointAbs j r≤16*q^r:=by
 have hj:=half_floor j
 have hr:=half_floor r
 have hden:0<halfProduct j*halfProduct r:=mul_pos (by linarith) (by linarith)
 have hdenfloor:(1/16:ℝ)≤halfProduct j*halfProduct r:=by nlinarith [mul_nonneg (show 0≤halfProduct j-1/4 by linarith) (show 0≤halfProduct r-1/4 by linarith)]
 have hp:q^(r*(r+1)/2)≤q^r:=pow_le_pow_of_le_one q_nonneg q_le_one (triangular_ge r)
 unfold geometricEndpointAbs
 apply (div_le_iff₀ hden).2
 exact hp.trans (by nlinarith [mul_nonneg (pow_nonneg q_nonneg r) (show 0≤halfProduct j*halfProduct r-1/16 by linarith)])

theorem geom_sum (n:ℕ):∑ i ∈ Finset.range n,q^i≤2:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   have hrec:∑ i ∈ Finset.range (n+1),q^i = 1+q*∑ i ∈ Finset.range n,q^i:=by
     rw [Finset.sum_range_succ']
     simp only [pow_zero, pow_succ, Finset.mul_sum]
     simp only [mul_comm, add_comm]
   rw [hrec]
   norm_num [q] at *
   linarith

theorem geom_total_budget (d:ℕ):∑ r ∈ Finset.range (d+1), geometricEndpointAbs (d-r) r≤32:=by
 calc
  _≤∑ r∈Finset.range (d+1),16*q^r:=Finset.sum_le_sum (fun r _=>geom_coeff_bound _ _)
  _=16*∑ r∈Finset.range (d+1),q^r:=by rw [Finset.mul_sum]
  _≤32:=by linarith [geom_sum (d+1)]

#print axioms half_floor
#print axioms geom_coeff_bound
#print axioms geom_sum
#print axioms geom_total_budget
end ActualGeometricMassNodes432
