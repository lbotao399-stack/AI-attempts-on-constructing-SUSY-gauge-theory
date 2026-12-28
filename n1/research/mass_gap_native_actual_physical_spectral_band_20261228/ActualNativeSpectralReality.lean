import XuGap.ActualMagneticSignMatrix
namespace XuGap.ActualNativeSpectralReality
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualMagneticSignMatrix XuGap.ActualMagneticWeightedSign XuGap.ActualMagneticGraphSeries
variable {I:Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem mapStar_mul (A B:Matrix I I ℂ):
    (A*B).map star=A.map star*B.map star:=by
  exact Matrix.map_mul (f:=starRingEnd ℂ)

omit [Fintype I] in
theorem mapStar_one:(1:Matrix I I ℂ).map star=1:=by
  ext i j
  by_cases h:i=j <;> simp [Matrix.one_apply,h]

theorem reality_power (E J:Matrix I I ℂ) (h:E*J=J*E.map star) (k:ℕ):
    E^k*J=J*(E^k).map star:=by
  induction k with
  | zero=>rw [pow_zero,one_mul,mapStar_one,mul_one]
  | succ k ih=>
      calc
        _=E*(E^k*J):=by rw [pow_succ',mul_assoc]
        _=E*(J*(E^k).map star):=by rw [ih]
        _=J*(E.map star*(E^k).map star):=by rw [←mul_assoc E J,h,mul_assoc]
        _=_:=by rw [pow_succ',mapStar_mul]

theorem signTail_entry_summable (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hE:∀ i,∑ j,‖E i j‖≤q) (i j:I):
    Summable (fun k:ℕ=>(signCoeff (k+1):ℂ)*(E^(k+1)) i j):=by
  have hg:Summable (fun k:ℕ=>q^k):=summable_geometric_of_norm_lt_one
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have hgt:Summable (fun k:ℕ=>q^(k+1)):=(summable_nat_add_iff 1).mpr hg
  apply Summable.of_norm_bounded _ hgt
  intro k
  have hpow:=weighted_defect_power (fun _ _ : I=>1) (fun _ _=>zero_le_one)
    (fun _=>rfl) (fun _ _ _=>by norm_num) E q hq (fun i=>by simpa using hE i) (k+1) i
  have hj:‖(E^(k+1)) i j‖≤∑ l,‖(E^(k+1)) i l‖:=
    Finset.single_le_sum (fun l _=>norm_nonneg _) (Finset.mem_univ j)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact ((mul_le_mul_of_nonneg_right (signCoeff_abs_le _) (norm_nonneg _)).trans_eq (one_mul _)).trans
    (hj.trans (by simpa using hpow))

/-- The sign correction preserves the same antiunitary intertwiner
by its convergent entrywise binomial series with real coefficients.
No choice of a quaternionic eigenbasis is made. -/
theorem signTail_reality (E J:Matrix I I ℂ) (h:E*J=J*E.map star)
    (q:ℝ) (hq:0≤q) (hq1:q<1) (hE:∀ i,∑ j,‖E i j‖≤q):
    weightedSignTail E*J=J*(weightedSignTail E).map star:=by
  ext i j
  change (∑ l,(∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) i l)*J l j)=
    ∑ l,J i l*star (∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) l j)
  have hs (l:I):Summable (fun k:ℕ=>(signCoeff (k+1):ℂ)*star ((E^(k+1)) l j)):=by
    convert (signTail_entry_summable E q hq hq1 hE l j).star using 1
    funext k
    simp [star_mul,Complex.star_def,mul_comm]
  have hl (l:I):(∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) i l)*J l j =
    ∑' k:ℕ,((signCoeff (k+1):ℂ)*(E^(k+1)) i l)*J l j:=
    (Summable.tsum_mul_right (J l j) (signTail_entry_summable E q hq hq1 hE i l)).symm
  have hr (l:I):J i l*star (∑' k:ℕ,(signCoeff (k+1):ℂ)*(E^(k+1)) l j)=
    ∑' k:ℕ,J i l*((signCoeff (k+1):ℂ)*star ((E^(k+1)) l j)):=by
    rw [tsum_star]
    have hsum:(∑' k:ℕ,star ((signCoeff (k+1):ℂ)*(E^(k+1)) l j))=
      ∑' k:ℕ,(signCoeff (k+1):ℂ)*star ((E^(k+1)) l j):=by
      apply tsum_congr
      intro k
      simp [star_mul,Complex.star_def,mul_comm]
    rw [hsum]
    exact (Summable.tsum_mul_left (J i l) (hs l)).symm
  simp_rw [hl,hr]
  rw [←Summable.tsum_finsetSum (fun l _=>(signTail_entry_summable E q hq hq1 hE i l).mul_right (J l j)),
    ←Summable.tsum_finsetSum (fun l _=>(hs l).mul_left (J i l))]
  apply tsum_congr
  intro k
  have hp:=congrArg (fun A:Matrix I I ℂ=>A i j) (reality_power E J h (k+1))
  change (∑ l,(E^(k+1)) i l*J l j)=∑ l,J i l*star ((E^(k+1)) l j) at hp
  calc
    _=(signCoeff (k+1):ℂ)*(∑ l,(E^(k+1)) i l*J l j):=by simp [Finset.mul_sum,mul_assoc]
    _=(signCoeff (k+1):ℂ)*(∑ l,J i l*star ((E^(k+1)) l j)):=by rw [hp]
    _=_:=by simp [Finset.mul_sum,mul_left_comm,mul_assoc]

theorem spectral_sign_reality (S J:Matrix I I ℂ) (hS:S.IsHermitian) (h:S*J=J*S.map star)
    (q:ℝ) (hq:0≤q) (hq1:q<1) (hE:∀ i,∑ j,‖(S*S-1) i j‖≤q):
    let T:=(hS.eigenvectorUnitary:Matrix I I ℂ)*
      Matrix.diagonal (fun k=>((hS.eigenvalues k/|hS.eigenvalues k|:ℝ):ℂ))*
      star (hS.eigenvectorUnitary:Matrix I I ℂ)
    T*J=J*T.map star:=by
  have mapSub (A B:Matrix I I ℂ):(A-B).map star=A.map star-B.map star:=by
    ext i j
    exact star_sub _ _
  have mapAdd (A B:Matrix I I ℂ):(A+B).map star=A.map star+B.map star:=by
    ext i j
    exact star_add _ _
  let E:=S*S-1
  have he:E*J=J*E.map star:=by
    unfold E
    rw [sub_mul,one_mul,mapSub,mapStar_one,mapStar_mul,mul_sub,mul_one,mul_assoc S S J,h,←mul_assoc S J,h]
    noncomm_ring
  have ht:=signTail_reality E J he q hq hq1 hE
  dsimp only
  rw [←weighted_sign_eq_spectral S hS q hq hq1 hE]
  change (S*(1+weightedSignTail E))*J=J*(S*(1+weightedSignTail E)).map star
  rw [mapStar_mul,mapAdd,mapStar_one]
  calc
    _=S*(J+weightedSignTail E*J):=by noncomm_ring
    _=S*(J+J*(weightedSignTail E).map star):=by rw [ht]
    _=S*J*(1+(weightedSignTail E).map star):=by noncomm_ring
    _=_:=by rw [h];noncomm_ring

end
end XuGap.ActualNativeSpectralReality
#print axioms XuGap.ActualNativeSpectralReality.mapStar_mul
#print axioms XuGap.ActualNativeSpectralReality.mapStar_one
#print axioms XuGap.ActualNativeSpectralReality.reality_power
#print axioms XuGap.ActualNativeSpectralReality.signTail_entry_summable
#print axioms XuGap.ActualNativeSpectralReality.signTail_reality
#print axioms XuGap.ActualNativeSpectralReality.spectral_sign_reality
