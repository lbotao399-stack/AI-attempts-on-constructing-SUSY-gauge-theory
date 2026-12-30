import RootCeiling
import RootLocal

/-!
# An explicit summable calendar with radii bounded by powers of a logarithm
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology

def rootClock (i : ℕ) := Real.sqrt (1 + Real.log ((i:ℝ)+1))

theorem rootClock.sq (i : ℕ) : rootClock i ^ 2 = 1 + Real.log ((i:ℝ)+1) :=
  Real.sq_sqrt (add_nonneg zero_le_one (Real.log_nonneg (by simp)))

theorem rootClock.one (i : ℕ) : 1 ≤ rootClock i := by
  rw [rootClock,Real.one_le_sqrt]
  exact le_add_of_nonneg_right (Real.log_nonneg (by simp))

theorem rootClock.pos (i : ℕ) : 0 < rootClock i := one_pos.trans_le (rootClock.one i)

theorem rootClock.radii (i : ℕ) :
    ∃ k : ℕ, rootClock i ^ 3 ≤ ((2:ℝ)^k)^2 ∧ ((2:ℝ)^k)^2 ≤ 4 * rootClock i ^ 3 := by
  obtain ⟨r,a,b⟩ := exists_nat_pow_near (one_le_pow₀ (n:=3) (rootClock.one i)) (by norm_num : (1:ℝ) < 4)
  refine ⟨r+1,?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
    exact b.le
  rw [←pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num,pow_succ']
  exact mul_le_mul_of_nonneg_left a (by norm_num)

theorem rootClock.growth (i : ℕ) :
    1/((i:ℝ)+1) ≤ 2*(rootClock (i+1)^2 - rootClock i^2) ∧ rootClock (i+1) ≤ 2*rootClock i := by
  have p : 0 < (i:ℝ)+1 := by positivity
  have q : 0 < (↑(i+1):ℝ)+1 := by positivity
  have s := Real.log_le_sub_one_of_pos (div_pos p q)
  rw [Real.log_div p.ne' q.ne'] at s
  have b : 1/((i:ℝ)+1) ≤ 2*(1-((i:ℝ)+1)/((↑(i+1):ℝ)+1)) := by
    push_cast
    field_simp
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [show (0:ℝ) ≤ i by positivity]
  constructor
  · rw [rootClock.sq,rootClock.sq]
    linarith only [b,s]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (rootClock.pos i).le)
  rw [mul_pow,rootClock.sq,rootClock.sq]
  have h := rootLog.step i
  have e := Real.log_nonneg (show 1 ≤ (i:ℝ)+1 by simp)
  linarith only [h,e,one_div_le_one_div_of_le one_pos (show 1 ≤ (i:ℝ)+1 by simp)]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootClock.sq
#print axioms XuGap.MagneticGrid.Centered.rootClock.one
#print axioms XuGap.MagneticGrid.Centered.rootClock.pos
#print axioms XuGap.MagneticGrid.Centered.rootClock.radii
#print axioms XuGap.MagneticGrid.Centered.rootClock.growth

/-!
# A depth-independent bound from differences of inverse square roots
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology

theorem rootClock.algebra {u v : ℝ} (a : 0 < u) (b : 0 < v) (p : u ≤ v) (q : v ≤ 2*u) :
    2*(v^2-u^2)/u^3 ≤ 12*(1/u-1/v) := by
  have h : 2*(v+u)*v ≤ 12*u^2 := by
    have e := mul_le_mul (show v+u ≤ 3*u by linarith) q b.le (by positivity)
    linarith only [e]
  rw [div_sub_div _ _ a.ne' b.ne',←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg a.le (sub_nonneg.mpr p))]

theorem rootClock.weight (i : ℕ) :
    1/(((i:ℝ)+1)*rootClock i^3) ≤ 12*(1/rootClock i - 1/rootClock (i+1)) := by
  obtain ⟨b,q⟩ := rootClock.growth i
  have a := rootClock.pos i
  have c := rootClock.pos (i+1)
  have p : rootClock i ≤ rootClock (i+1) := by
    apply le_of_sq_le_sq _ c.le
    linarith only [b, show (0:ℝ) < 1/((i:ℝ)+1) by positivity]
  rw [←div_div]
  exact (div_le_div_of_nonneg_right b (by positivity)).trans (rootClock.algebra a c p q)

theorem rootClock.total (N : ℕ) :
    (∑ i ∈ range N, 1/(((i:ℝ)+1)*rootClock i^3)) ≤ 12 := by
  have a := sum_le_sum (s:=range N) fun i _ => rootClock.weight i
  rw [←mul_sum,sum_sub_distrib] at a
  apply a.trans
  have u := sum_range_sub (fun i => 1/rootClock i) N
  rw [sum_sub_distrib,show rootClock 0 = 1 by norm_num [rootClock]] at u
  linarith only [u,one_div_pos.mpr (rootClock.pos N)]

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootClock.algebra
#print axioms XuGap.MagneticGrid.Centered.rootClock.weight
#print axioms XuGap.MagneticGrid.Centered.rootClock.total

/-!
# The finite correction above the exact optimum on arbitrary changing meshes and depths
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology

def rootExcess (α β : ℝ) (k : ℕ) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (_hn : NeZero n) (ι τ : Type) (_i : Fintype ι) (_d : DecidableEq ι) (_t : Fintype τ)
    (D : Matrix τ ι ℝ) (M : Matrix τ τ ℝ) (Q : Matrix (Link n × Fin 3) ι ℝ)
    (C : Matrix ι ι ℝ) (T : Matrix (Fin 3) ι ℝ)
    (x : Site n) (j : Fin 3) (f : Site n → ℝ),
    C.PosSemidef ∧ C * rootHessian D M Q α = 1 ∧ rootTest D Q T x j ∧ rootGreen x f ∧
      (rootVariance (rootCorrected T (rootAdjoint j) (rootBonds (rootTrial x k)) Q) C -
         rootVariance (rootCorrected T (rootAdjoint j) (rootBonds f) Q) C) / β = v

theorem rootExcess.bound {α β v : ℝ} (h : rootExcess α β k v) (a : 0 < α) (b : 0 < β) :
    0 ≤ v ∧ v ≤ 120 / (α * β * ((2:ℝ)^k)^2) := by
  obtain ⟨n,hn,ι,τ,i,d,t,D,M,Q,C,T,x,j,f,p,c,s,u,rfl⟩ := h
  exact rootTrial.optimal s p a c u k b

def rootMixture (α β : ℝ) (k : ℕ) (v : ℝ) : Prop :=
  ∃ (ι : Type) (_i : Fintype ι) (q w : ι → ℝ), (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
    (∀ i, rootExcess α β k (w i)) ∧ ∑ i, q i * w i = v

theorem rootMixture.bound {α β v : ℝ} (h : rootMixture α β k v) (a : 0 < α) (b : 0 < β) :
    0 ≤ v ∧ v ≤ 120 / (α * β * ((2:ℝ)^k)^2) := by
  obtain ⟨ι,i,q,w,p,c,u,rfl⟩ := h
  refine ⟨sum_nonneg fun j _ => mul_nonneg (p j) ((u j).bound a b).1,?_⟩
  have e := sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_left ((u j).bound a b).2 (p j)
  rwa [← Finset.sum_mul,c,one_mul] at e

def rootLimit (α β : ℝ) (k : ℕ) (v : ℝ) :=
  ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 v) ∧ ∀ᶠ i in atTop, rootMixture α β k (w i)

theorem rootLimit.bound {α β v : ℝ} (h : rootLimit α β k v) (a : 0 < α) (b : 0 < β) :
    0 ≤ v ∧ v ≤ 120 / (α * β * ((2:ℝ)^k)^2) := by
  obtain ⟨w,t,e⟩ := h
  exact ⟨ge_of_tendsto t (e.mono fun _ s => (s.bound a b).1),
    le_of_tendsto t (e.mono fun _ s => (s.bound a b).2)⟩

theorem rootLimit.calendar :
    ∃ r : ℕ → ℕ, (∀ i, ((2:ℝ)^r i)^2 ≤ 4 * rootClock i^3) ∧
      ∀ (N : ℕ) (α A : ℝ) (β v : ℕ → ℝ), 0 < α → 0 < A →
        (∀ i < N, 0 < β i ∧ A*((↑(N-1-i):ℝ)+1) ≤ α*β i ∧
          rootLimit α (β i) (r (N-1-i)) (v i)) →
        0 ≤ ∑ i ∈ range N, v i ∧ ∑ i ∈ range N, v i ≤ 1440 / A := by
  choose r h using rootClock.radii
  refine ⟨r,fun i => (h i).2,?_⟩
  intro N α A β v a p w
  refine ⟨sum_nonneg fun i u => ((w i (mem_range.mp u)).2.2.bound a (w i (mem_range.mp u)).1).1,?_⟩
  have b := mul_le_mul_of_nonneg_left (rootClock.total N) (show 0 ≤ 120 / A by positivity)
  rw [←sum_range_reflect (fun i : ℕ => 1/(((i:ℝ)+1)*rootClock i^3)),Finset.mul_sum] at b
  refine le_trans (sum_le_sum ?_) (b.trans_eq (by ring))
  intro i m
  obtain ⟨f,g,s⟩ := w i (mem_range.mp m)
  refine (s.bound a f).2.trans ?_
  have u := rootClock.pos (N-1-i)
  have z := mul_le_mul g (h (N-1-i)).1 (pow_nonneg u.le _) (mul_pos a f).le
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) z).trans_eq (by
    rw [mul_assoc A,div_mul_div_comm,mul_one])

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootExcess.bound
#print axioms XuGap.MagneticGrid.Centered.rootMixture.bound
#print axioms XuGap.MagneticGrid.Centered.rootLimit.bound
#print axioms XuGap.MagneticGrid.Centered.rootLimit.calendar
