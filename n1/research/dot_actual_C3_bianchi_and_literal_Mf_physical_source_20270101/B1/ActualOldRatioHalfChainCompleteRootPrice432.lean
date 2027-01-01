import ActualOldRatioHalfChainMarkedFactorMatrix432

/-! Exact marked-factor half-chain root price. E and G
are the genuine nonnegative original sqrt-absolute
weighted defect and terminal Gram matrices; hit entries
X_E/X_G use actual COMPLETE physical factor packets.
No root price inferred from endpoint distance alone.
Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (E G:Matrix I I ℝ)(ε c:ℝ)
variable (hε:0≤ε)(hc:0≤c)
variable (hE:∀i j,0≤E i j)(hG:∀i j,0≤G i j)
variable (hEr:∀i,(∑j:I,E i j)≤ε)(hEc:∀j,(∑i:I,E i j)≤ε)
variable (hGr:∀i,(∑j:I,G i j)≤c)

theorem actualOldRatioPositiveMatrixMulNonneg432(P S:Matrix I I ℝ)
    (hp:∀i j,0≤P i j)(hs:∀i j,0≤S i j)(i j:I):0≤(P*S) i j:=by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _=>mul_nonneg (hp i k) (hs k j)

theorem actualOldRatioHalfChainPowerNonneg432(k:ℕ)(i j:I):0≤(E^k) i j:=by
  induction k generalizing i j with
  | zero=>simp [Matrix.one_apply];split <;> norm_num
  | succ k ih=>
    rw [pow_succ']
    exact actualOldRatioPositiveMatrixMulNonneg432 E (E^k) hE ih i j

theorem actualOldRatioHalfChainSuffixNonneg432(k:ℕ)(i j:I):0≤(E^k*G) i j:=
  actualOldRatioPositiveMatrixMulNonneg432 (E^k) G
    (actualOldRatioHalfChainPowerNonneg432 E hE k) hG i j

theorem actualOldRatioHalfChainPrefixCol432(k:ℕ)(j:I):
    (∑i:I,(E^k) i j)≤ε^k:=by
  induction k generalizing j with
  | zero=>simp [Matrix.one_apply]
  | succ k ih=>
    simp only [pow_succ,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    calc
      _≤∑a:I,ε^k*E a j:=Finset.sum_le_sum (fun a _=>
        mul_le_mul_of_nonneg_right (ih a) (hE a j))
      _=ε^k*(∑a:I,E a j):=by rw [Finset.mul_sum]
      _≤ε^k*ε:=mul_le_mul_of_nonneg_left (hEc j) (by positivity)
      _=_:=by rw [pow_succ]

theorem actualOldRatioHalfChainSuffixRow432(k:ℕ)(i:I):
    (∑j:I,(E^k*G) i j)≤ε^k*c:=by
  induction k generalizing i with
  | zero=>simpa using hGr i
  | succ k ih=>
    simp only [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    calc
      _≤∑a:I,E i a*(ε^k*c):=Finset.sum_le_sum (fun a _=>
        mul_le_mul_of_nonneg_left (ih a) (hE i a))
      _=(∑a:I,E i a)*(ε^k*c):=by rw [Finset.sum_mul]
      _≤ε*(ε^k*c):=mul_le_mul_of_nonneg_right (hEr i) (by positivity)
      _=_:=by rw [pow_succ'];ring

variable (XE XG:Matrix I I ℝ)(δE δG:ℝ)
variable (hδE:0≤δE)(hδG:0≤δG)
variable (hXE:∀i j,0≤XE i j)(hXG:∀i j,0≤XG i j)
variable (hHitE:(∑i:I,∑j:I,XE i j)≤δE)
variable (hHitG:(∑i:I,∑j:I,XG i j)≤δG)

theorem actualOldRatioHalfChainMarkedERoot432(k s:ℕ):
    (∑i:I,∑j:I,(E^k*XE*(E^s*G)) i j)≤
      ε^(k+s)*c*δE:=by
  have h:=actualOldRatioMarkedFactorMassBound432 (E^k) XE (E^s*G)
    (ε^k) (ε^s*c) δE (by positivity) (by positivity) hδE
    (actualOldRatioHalfChainPowerNonneg432 E hE k) hXE
    (actualOldRatioHalfChainSuffixNonneg432 E G hE hG s)
    (actualOldRatioHalfChainPrefixCol432 E ε hε hE hEc k)
    (actualOldRatioHalfChainSuffixRow432 E G ε c hε hc hE hEr hGr s) hHitE
  exact h.trans_eq (by rw [pow_add];ring)

theorem actualOldRatioHalfChainMarkedGRoot432(n:ℕ):
    (∑i:I,∑j:I,(E^n*XG) i j)≤ε^n*δG:=by
  have h:=actualOldRatioMarkedFactorMassBound432 (E^n) XG (1:Matrix I I ℝ)
    (ε^n) 1 δG (by positivity) (by norm_num) hδG
    (actualOldRatioHalfChainPowerNonneg432 E hE n) hXG
    (fun i j=>by rw [Matrix.one_apply];split <;> norm_num)
    (actualOldRatioHalfChainPrefixCol432 E ε hε hE hEc n)
    (fun i=>by simp [Matrix.one_apply]) hHitG
  simpa using h

/-- n+1 true E positions, one chosen marked factor. Positive
sum over each genuine possible hit position plus terminal G
overcounts a path with multiple hits only in this bound. -/
theorem actualOldRatioHalfChainAllMarkedRoot432(n:ℕ):
    (∑k:Fin(n+1),∑i:I,∑j:I,(E^k.val*XE*(E^(n-k.val)*G)) i j)+
      (∑i:I,∑j:I,(E^(n+1)*XG) i j)≤
      (n+1:ℝ)*ε^n*c*δE+ε^(n+1)*δG:=by
  have hEprice (k:Fin(n+1)):
      (∑i:I,∑j:I,(E^k.val*XE*(E^(n-k.val)*G)) i j)≤ε^n*c*δE:=by
    have h:=actualOldRatioHalfChainMarkedERoot432 E G ε c hε hc hE hG hEr hEc hGr
      XE δE hδE hXE hHitE k.val (n-k.val)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)] at h
  calc
    _≤(∑_k:Fin(n+1),ε^n*c*δE)+ε^(n+1)*δG:=
      add_le_add (Finset.sum_le_sum (fun k _=>hEprice k))
        (actualOldRatioHalfChainMarkedGRoot432 E ε hε hE hEc XG δG hδG hXG hHitG (n+1))
    _=_:=by simp [nsmul_eq_mul];ring

end
end Step17Source.Occupied.Marked
