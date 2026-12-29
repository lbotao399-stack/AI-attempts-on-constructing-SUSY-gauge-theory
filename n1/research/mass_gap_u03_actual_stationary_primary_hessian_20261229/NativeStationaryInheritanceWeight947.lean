import Mathlib
namespace XuGap.NativeStationaryInheritanceWeight947
noncomputable section
open scoped BigOperators
open Filter Real

def rootedWeight (a r:ℝ):ℝ:=(1+r)*Real.exp (a*r)

theorem rootedWeight_nonneg (a r:ℝ) (hr:0 ≤ r):0 ≤ rootedWeight a r:=by
  unfold rootedWeight
  positivity

theorem rootedWeight_mono (a r s:ℝ) (ha:0 ≤ a) (hr:0 ≤ r) (hrs:r ≤ s):
    rootedWeight a r ≤ rootedWeight a s:=by
  unfold rootedWeight
  exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs ha))
    (Real.exp_nonneg _) (by linarith)

theorem rootedWeight_add (a r s:ℝ) (hr:0 ≤ r) (hs:0 ≤ s):
    rootedWeight a (r+s) ≤ rootedWeight a r*rootedWeight a s:=by
  unfold rootedWeight
  rw [mul_add,Real.exp_add]
  have h:1+(r+s) ≤ (1+r)*(1+s):=by nlinarith [mul_nonneg hr hs]
  calc
    _ ≤ ((1+r)*(1+s))*(Real.exp (a*r)*Real.exp (a*s)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem rootedWeight_sum (a:ℝ) {I:Type*} (s:Finset I) (r:I→ℝ) (hr:∀ i∈s,0 ≤ r i):
    rootedWeight a (∑ i∈s,r i) ≤ ∏ i∈s,rootedWeight a (r i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [rootedWeight]
  | @insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hi0:=hr i (Finset.mem_insert_self _ _)
    have hs0:∀ j∈s,0 ≤ r j:=fun j hj=>hr j (Finset.mem_insert_of_mem hj)
    have hsum:=Finset.sum_nonneg hs0
    exact (rootedWeight_add a _ _ hi0 hsum).trans
      (mul_le_mul_of_nonneg_left (ih hs0) (rootedWeight_nonneg a _ hi0))

/-- Exact ordinary and rebased inherited weight of Stationary(3).
k ≤ 2, L≥k+1 is imposed in original coarse reverse bound. The same
input rate a is retained. No repeated rate shrink per scale. -/
theorem inherited_weight_bound (k:ℕ) (L a m r s out:ℝ)
    (u:Fin k→ℝ) (_hk:k ≤ 2) (hL:1 ≤ L) (ha:0 ≤ a)
    (hm:0 ≤ m) (hr:0 ≤ r) (hs:0 ≤ s) (hu:∀ i,0 ≤ u i) (hout:0 ≤ out)
    (hGeom:out ≤ m/L+(k+1)+((k+1:ℕ):ℝ)*r+s+∑ i,u i):
    rootedWeight a out ≤ rootedWeight a ((k+1:ℕ):ℝ)*rootedWeight a m*
      rootedWeight a (((k+1:ℕ):ℝ)*r)*rootedWeight a s*(∏ i,rootedWeight a (u i)):=by
  let k1:ℝ:=((k+1:ℕ):ℝ)
  have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hml:m/L ≤ m:=by apply (div_le_iff₀ hL0).mpr; nlinarith [mul_nonneg hm (sub_nonneg.mpr hL)]
  have hk1:0 ≤ k1:=by dsimp [k1];positivity
  have hc:0 ≤ k1*r:=mul_nonneg hk1 hr
  have hsum:0 ≤ ∑ i,u i:=Finset.sum_nonneg fun i _=>hu i
  have hh:out ≤ k1+m+k1*r+s+∑ i,u i:=by
    push_cast at hGeom
    dsimp [k1]
    push_cast
    linarith
  calc
    _ ≤ rootedWeight a (k1+m+k1*r+s+∑ i,u i):=rootedWeight_mono a _ _ ha hout hh
    _ ≤ rootedWeight a (k1+m+k1*r+s)*rootedWeight a (∑ i,u i):=
      rootedWeight_add a _ _ (by positivity) hsum
    _ ≤ rootedWeight a (k1+m+k1*r+s)*(∏ i,rootedWeight a (u i)):=
      mul_le_mul_of_nonneg_left (rootedWeight_sum a Finset.univ u (fun i _=>hu i)) (rootedWeight_nonneg a _ (by positivity))
    _ ≤ _:=by
      have h1:=rootedWeight_add a k1 m hk1 hm
      have h2:=rootedWeight_add a (k1+m) (k1*r) (by positivity) hc
      have h3:=rootedWeight_add a (k1+m+k1*r) s (by positivity) hs
      have h4:=h2.trans (mul_le_mul_of_nonneg_right h1 (rootedWeight_nonneg a _ hc))
      have h5:=h3.trans (mul_le_mul_of_nonneg_right h4 (rootedWeight_nonneg a _ hs))
      exact mul_le_mul_of_nonneg_right h5 (Finset.prod_nonneg fun i _=>rootedWeight_nonneg a _ (hu i))

/-- Reversed coarse endpoint uses (k+1)m/L in the original geometric
reserve, which is  ≤ m for the original fixed L≥k+1. -/
theorem reverse_inherited_weight_bound (k:ℕ) (L a m r s out:ℝ)
    (u:Fin k→ℝ) (hk:k ≤ 2) (hL:((k+1:ℕ):ℝ) ≤ L) (ha:0 ≤ a)
    (hm:0 ≤ m) (hr:0 ≤ r) (hs:0 ≤ s) (hu:∀ i,0 ≤ u i) (hout:0 ≤ out)
    (hGeom:out ≤ ((k+1:ℕ):ℝ)*m/L+(k+1)+((k+1:ℕ):ℝ)*r+s+∑ i,u i):
    rootedWeight a out ≤ rootedWeight a ((k+1:ℕ):ℝ)*rootedWeight a m*
      rootedWeight a (((k+1:ℕ):ℝ)*r)*rootedWeight a s*(∏ i,rootedWeight a (u i)):=by
  have hL0:0<L:=lt_of_lt_of_le (by positivity) hL
  have hml:((k+1:ℕ):ℝ)*m/L ≤ m:=(div_le_iff₀ hL0).mpr
    (by nlinarith [mul_le_mul_of_nonneg_right hL hm])
  exact inherited_weight_bound k 1 a m r s out u hk le_rfl ha hm hr hs hu hout
    (by rw [div_one];linarith)

end
end XuGap.NativeStationaryInheritanceWeight947
#print axioms XuGap.NativeStationaryInheritanceWeight947.rootedWeight_nonneg
#print axioms XuGap.NativeStationaryInheritanceWeight947.rootedWeight_mono
#print axioms XuGap.NativeStationaryInheritanceWeight947.rootedWeight_add
#print axioms XuGap.NativeStationaryInheritanceWeight947.rootedWeight_sum
#print axioms XuGap.NativeStationaryInheritanceWeight947.inherited_weight_bound
#print axioms XuGap.NativeStationaryInheritanceWeight947.reverse_inherited_weight_bound
