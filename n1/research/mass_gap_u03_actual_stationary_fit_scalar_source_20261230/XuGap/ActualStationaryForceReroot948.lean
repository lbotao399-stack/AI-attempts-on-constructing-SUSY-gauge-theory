import XuGap.ActualStationaryOpenAliasMajorant948

/-! Actual classical force extraction selects an occurrence of an
original rooted scalar Taylor word. Repeated occurrences are distinct.
Changing the root to that actual fine link spends a fixed exponential
reserve, allowing summing original action roots with no volume factor. -/
noncomputable section
namespace XuGap.ActualStationaryForceReroot948
open scoped BigOperators
variable {X:Type*} [Fintype X] [DecidableEq X]
variable {Λ:Type*}

omit [Fintype X] [DecidableEq X] in
theorem reroot_force_weight (d:X→X→ℝ) (hs:∀ x y,d x y=d y x)
    (ht:∀ x y z,d x z≤d x y+d y z)
    (k:ℕ) (o e:X) (p:Fin k→X) (R a:ℝ) (ha:0≤a)
    (hroot:d o e≤R) (hmark:∑ i,d o (p i)≤R):
    Real.exp (a*(∑ i,d e (p i)))≤
      Real.exp (((k:ℝ)+2)*a*R)*Real.exp (-a*d o e):=by
  have h:∑ i,d e (p i)≤(k:ℝ)*d o e+∑ i,d o (p i):=by
    calc
      _≤∑ i:Fin k,(d o e+d o (p i)):=Finset.sum_le_sum fun i _=>by rw [hs o e];exact ht e o (p i)
      _ = _ := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
  have h2:∑ i,d e (p i)+d o e≤((k:ℝ)+2)*R:=by
    have h3:=mul_le_mul_of_nonneg_left hroot (by positivity:(0:ℝ)≤(k:ℝ)+1)
    linarith
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh:=mul_le_mul_of_nonneg_left h2 ha
  calc
    _ = a*(∑ i,d e (p i)+d o e)-a*d o e:=by ring
    _ ≤ _ := by
      linarith only [hh]

theorem force_row_reroot (d:X→X→ℝ) (hd:∀ x y,0≤d x y)
    (hs:∀ x y,d x y=d y x) (ht:∀ x y z,d x z≤d x y+d y z)
    (k:ℕ) (marks:X→Λ→Fin k→X) (R:X→Λ→ℝ) (z:X→Λ→ℝ)
    (e:X) (a C M:ℝ) (ha:0≤a) (hC:0≤C) (_hM:0≤M)
    (hz:∀ o l,0≤z o l)
    (hmark:∀ o l,∑ i,d o (marks o l i)≤R o l)
    (hS:∀ o,Summable (fun l=>Real.exp (((k:ℝ)+2)*a*R o l)*z o l))
    (hMass:∀ o,∑' l,Real.exp (((k:ℝ)+2)*a*R o l)*z o l≤C)
    (hPack:∑ o,Real.exp (-a*d o e)≤M):
    (∑ o,∑' l,∑ i:Fin k,if marks o l i=e then Real.exp (a*(∑ j,d e (marks o l j)))*z o l else 0)
      ≤(k:ℝ)*C*M:=by
  let w:=fun o l=>Real.exp (((k:ℝ)+2)*a*R o l)*z o l
  have hterm (o:X)(l:Λ)(i:Fin k):
      (if marks o l i=e then Real.exp (a*(∑ j,d e (marks o l j)))*z o l else 0)≤
        w o l*Real.exp (-a*d o e):=by
    split
    · rename_i he
      have hroot:d o e≤R o l:=by
        rw [←he]
        exact (Finset.single_le_sum (fun j _=>hd o (marks o l j)) (Finset.mem_univ i)).trans (hmark o l)
      have h:=mul_le_mul_of_nonneg_right (reroot_force_weight d hs ht k o e (marks o l) (R o l) a ha hroot (hmark o l)) (hz o l)
      unfold w
      rwa [mul_assoc, mul_comm (Real.exp (-a*d o e)) (z o l), ←mul_assoc] at h
    · dsimp [w]; exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hz o l)) (Real.exp_nonneg _)
  have hsum (o:X): (∑' l,∑ i:Fin k,if marks o l i=e then Real.exp (a*(∑ j,d e (marks o l j)))*z o l else 0)
      ≤(k:ℝ)*C*Real.exp (-a*d o e):=by
    let f:=fun l=>∑ i:Fin k,if marks o l i=e then Real.exp (a*(∑ j,d e (marks o l j)))*z o l else 0
    have hf0:∀ l,0≤f l:=by
      intro l
      unfold f
      apply Finset.sum_nonneg
      intro i _
      split
      · exact mul_nonneg (Real.exp_nonneg _) (hz o l)
      · exact le_rfl
    have hle:∀ l,f l≤(k:ℝ)*(w o l*Real.exp (-a*d o e)):=by
      intro l;unfold f
      calc
        _≤∑ _i:Fin k,w o l*Real.exp (-a*d o e):=Finset.sum_le_sum (fun i _=>hterm o l i)
        _=_:=by simp [nsmul_eq_mul]
    have hmajor:Summable (fun l=>(k:ℝ)*(w o l*Real.exp (-a*d o e))):=((hS o).mul_right _).mul_left _
    have hf:=Summable.of_nonneg_of_le hf0 hle hmajor
    calc
      _≤∑' l,(k:ℝ)*(w o l*Real.exp (-a*d o e)):=hf.tsum_le_tsum hle hmajor
      _=(k:ℝ)*(∑' l,w o l)*Real.exp (-a*d o e):=by rw [tsum_mul_left,tsum_mul_right];ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMass o) (by positivity)) (Real.exp_nonneg _)
  calc
    _≤∑ o,(k:ℝ)*C*Real.exp (-a*d o e):=Finset.sum_le_sum (fun o _=>hsum o)
    _=(k:ℝ)*C*(∑ o,Real.exp (-a*d o e)):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left hPack (by positivity)

end XuGap.ActualStationaryForceReroot948
end
#print axioms XuGap.ActualStationaryForceReroot948.reroot_force_weight
#print axioms XuGap.ActualStationaryForceReroot948.force_row_reroot
