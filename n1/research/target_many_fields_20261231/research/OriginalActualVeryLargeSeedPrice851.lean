import OriginalActualNativeOwnerSeedCount851

/-! Original (10.14) very-large input and noise seed absorption.
The true primitive r_p/n_b thresholds define the cardinalities;
large fine has remaining t r, large noise n². No cardinal used as
an independent uncut quadratic strong-field energy. -/
namespace XuGap.ActualVeryLargeSeedPrice851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualCompleteFineReserve851 ActualNativeOwnerSeedCount851 ActualNativeNoiseReserve851
open scoped BigOperators
noncomputable section
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
 [DecidableEq F] [DecidableEq C] {n m:ℕ} [NeZero n] [NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def veryFine (A:Finset F)(T:ℝ):Finset F:=by classical exact A.filter (fun p=>T<chord (X.fineGroup p))
def veryNoise (A:Finset B)(T:ℝ):Finset B:=by classical exact A.filter (fun p=>T<chord (X.noiseGroup p))
def fineLinear (A:Finset F):ℝ:=X.t*(∑ p∈S X∩A,chord (X.fineGroup p))
def noiseSquares (A:Finset B)(δ:ℝ):ℝ:=∑ b∈noiseSeedSet X A δ,chord (X.noiseGroup b)^2

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq C] [NeZero m] in
theorem veryFineCount (A:Finset F)(T:ℝ)(ht:0≤X.t)(hT:X.t≤T):
    X.t*T*((veryFine X A T).card:ℝ)≤fineLinear X A:=by
  classical
  have hsub:veryFine X A T⊆S X∩A:=by
    intro p hp
    have hp':p∈A ∧ T<chord (X.fineGroup p):=Finset.mem_filter.mp hp
    exact Finset.mem_inter.mpr ⟨by simp [S,ActualFailedSelectorWitnessPrice851.strong,hT.trans_lt hp'.2],hp'.1⟩
  have h₁:T*((veryFine X A T).card:ℝ)≤∑ p∈veryFine X A T,chord (X.fineGroup p):=by
    calc
      _=∑ p∈veryFine X A T,T:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _≤_:=Finset.sum_le_sum (fun p hp=>(Finset.mem_filter.mp hp).2.le)
  have h₂:(∑ p∈veryFine X A T,chord (X.fineGroup p))≤∑ p∈S X∩A,chord (X.fineGroup p):=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>Real.sqrt_nonneg _)
  unfold fineLinear
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h₁.trans h₂) ht

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
theorem veryNoiseCount (A:Finset B)(δ T:ℝ)(hT:0≤T)(hthreshold:δ*X.t≤T):
    T^2*((veryNoise X A T).card:ℝ)≤noiseSquares X A δ:=by
  classical
  have hsub:veryNoise X A T⊆noiseSeedSet X A δ:=by
    intro p hp
    have hp':p∈A ∧ T<chord (X.noiseGroup p):=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp'.1,hthreshold.trans hp'.2.le⟩
  have h₁:T^2*((veryNoise X A T).card:ℝ)≤∑ p∈veryNoise X A T,chord (X.noiseGroup p)^2:=by
    calc
      _=∑ p∈veryNoise X A T,T^2:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _≤_:=Finset.sum_le_sum (fun p hp=>pow_le_pow_left₀ hT (Finset.mem_filter.mp hp).2.le 2)
  exact h₁.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>sq_nonneg _))

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq C] [NeZero n] [NeZero m] in
theorem noiseLinearToSquares (A:Finset B)(W:ℝ)(hW:0<W)(ht:0≤X.t):
    X.t*(∑ b∈veryNoise X A (2*W*X.t),chord (X.noiseGroup b))≤(1/(2*W))*noiseSquares X A W:=by
  classical
  have hsub:veryNoise X A (2*W*X.t)⊆noiseSeedSet X A W:=by
    intro b hb
    have hb':b∈A ∧ 2*W*X.t<chord (X.noiseGroup b):=Finset.mem_filter.mp hb
    have hh:W*X.t≤2*W*X.t:=by nlinarith only [mul_nonneg hW.le ht]
    exact Finset.mem_filter.mpr ⟨hb'.1,hh.trans hb'.2.le⟩
  have hpoint:∀ b∈veryNoise X A (2*W*X.t),X.t*chord (X.noiseGroup b)≤(1/(2*W))*chord (X.noiseGroup b)^2:=by
    intro b hb
    have h:(2*W*X.t)<chord (X.noiseGroup b):=(Finset.mem_filter.mp hb).2
    rw [one_div,mul_comm ((2*W)⁻¹),←div_eq_mul_inv]
    apply (le_div_iff₀ (show 0<2*W by positivity)).2
    have h0:0≤chord (X.noiseGroup b):=Real.sqrt_nonneg _
    have hh:=mul_le_mul_of_nonneg_right h.le h0
    nlinarith only [hh]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _=>sq_nonneg _)) (by positivity)

end
end XuGap.ActualVeryLargeSeedPrice851
#print axioms XuGap.ActualVeryLargeSeedPrice851.veryFineCount
#print axioms XuGap.ActualVeryLargeSeedPrice851.veryNoiseCount
#print axioms XuGap.ActualVeryLargeSeedPrice851.noiseLinearToSquares
