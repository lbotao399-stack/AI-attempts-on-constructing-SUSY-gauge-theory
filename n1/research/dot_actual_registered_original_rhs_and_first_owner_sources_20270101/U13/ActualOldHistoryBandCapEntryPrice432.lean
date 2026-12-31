import ActualOldHistoryPhysicalBand432

/-! Direct all-real actual smooth cumulative grouped color cap
entry bound. The full original matrix is capped before resolving
a color entry; each literal entry is bounded by its true HS sum.
No spectral gap, physical plateau or new force normalization. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}

theorem actualOldBandColorEntryHSsq432(A:ActualColorBlock)(c d:Fin 3):
    ‖A c d‖^2≤actualBandColorHSsq A:=by
  unfold actualBandColorHSsq
  exact (Finset.single_le_sum (fun b _=>sq_nonneg ‖A c b‖) (Finset.mem_univ d)).trans
    (Finset.single_le_sum (fun a _=>Finset.sum_nonneg(fun b _=>sq_nonneg ‖A a b‖)) (Finset.mem_univ c))

theorem actualOldHistoryBandCappedEntryBound432(U:Paper.GaugeField N)(x:Paper.Lattice N)
    (η K:ℝ)(hη:0<η)(hK:0<K)(p:ActualOccupiedTwoBandPaths)(c d:Fin 3):
    ‖actualBandCappedDifference U x η K p c d‖≤2*K*η*(1+(actualBandJoinedRoute p).length:ℝ)^2:=by
  let A:=actualBandColorDifference U x p
  let δ:=K*η*(1+(actualBandJoinedRoute p).length:ℝ)^2
  have hδ:0<δ:=by dsimp [δ]; positivity
  have hS:actualBandDifferenceScale η K p=δ^2:=rfl
  let q:=actualBandColorHSsq A/δ^2
  have hq:0≤q:=div_nonneg (Finset.sum_nonneg (fun a _=>Finset.sum_nonneg(fun b _=>sq_nonneg ‖A a b‖))) (sq_nonneg δ)
  have hcap:‖actualBandCappedDifference U x η K p c d‖=
      actualBareBlockProfile q*‖A c d‖:=by
    unfold actualBandCappedDifference
    rw [hS]
    simp [A,q,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg(actualBareBlockProfile_nonneg q)]
  by_cases h4:4≤q
  · rw [hcap,actualBareBlockProfile_zero q h4,zero_mul]
    positivity
  · have h4':q<4:=lt_of_not_ge h4
    have hsq:(‖A c d‖)^2<4*δ^2:=
      (actualOldBandColorEntryHSsq432 A c d).trans_lt
        ((div_lt_iff₀ (sq_pos_of_pos hδ)).mp h4')
    have hn:‖A c d‖≤2*δ:=by
      by_contra! hn
      nlinarith [norm_nonneg (A c d)]
    rw [hcap]
    exact (mul_le_of_le_one_left (norm_nonneg _) (actualBareBlockProfile_le_one q)).trans
      (by simpa [δ,mul_assoc] using hn)

theorem actualOldBandBinomialCoeffAbsLeOne432(k:ℕ):
    ‖actualBandBinomialCoefficient k‖≤1:=by
  have hchoose:Nat.choose (2*k) k≤4^k:=by
    rw [show (4:ℕ)^k=2^(2*k) by rw [pow_mul];norm_num]
    exact Nat.choose_le_two_pow _ _
  unfold actualBandBinomialCoefficient
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    Complex.norm_natCast,Complex.norm_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using (show (Nat.choose (2*k) k:ℝ)≤(4:ℝ)^k from by exact_mod_cast hchoose)

end
end Step17Source.Occupied.Marked
