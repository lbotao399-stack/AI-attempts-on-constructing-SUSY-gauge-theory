import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact four-axis finite character Parseval for the actual mixed-radix
residue probability coefficients of the centered stationary filter.
No M^4 loss in each fixed derivative coefficient family. -/
namespace OriginalActualAliasParseval
open scoped BigOperators
open ZMod AddChar Complex
noncomputable section
variable {M:ℕ} [NeZero M]
abbrev Residue := Fin 4→ZMod M

def chi (u r:Residue (M:=M)):ℂ := ∏ μ:Fin 4,stdAddChar (u μ*r μ)

theorem actualChar_conj (x:ZMod M):
    star (stdAddChar x)=stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply]
  change star (ZMod.toCircle x:ℂ) = (ZMod.toCircle x:ℂ)⁻¹
  rw [←Circle.coe_inv, Circle.coe_inv_eq_conj]
  rfl

theorem actualChi_pair (u v r:Residue (M:=M)):
    chi u r * star (chi v r)=chi (u-v) r := by
  unfold chi
  rw [show star (∏ μ:Fin 4,stdAddChar (v μ*r μ)) =
    ∏ μ:Fin 4,star (stdAddChar (v μ*r μ)) by exact map_prod (starRingEnd ℂ) _ _]
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro μ _
  rw [actualChar_conj,←AddChar.map_add_eq_mul]
  congr 1
  simp only [Pi.sub_apply,sub_eq_add_neg,add_mul,neg_mul]

theorem actualChar_sum (t:ZMod M):
    (∑ i:ZMod M,stdAddChar (t*i))=if t=0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar M h)

theorem actualChi_orthog (u v:Residue (M:=M)):
    (∑ r:Residue,chi u r * star (chi v r))=if u=v then (M:ℂ)^4 else 0 := by
  simp_rw [actualChi_pair]
  unfold chi
  rw [←Fintype.prod_sum (fun μ : Fin 4 => fun j : ZMod M => stdAddChar ((u-v) μ*j))]
  simp_rw [actualChar_sum]
  by_cases h:u=v
  · subst v
    simp
  · have hn:∃ μ,u μ≠v μ:=by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨μ,hμ⟩:=hn
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ μ)
    simp [Pi.sub_apply,sub_ne_zero.mpr hμ]

def actualFourier (f:Residue (M:=M)→ℂ)(r:Residue (M:=M)):ℂ :=
  ∑ u:Residue,f u*chi u r

theorem actualParseval_pair (f:Residue (M:=M)→ℂ):
    (∑ r:Residue,actualFourier f r * star (actualFourier f r)) =
      (M:ℂ)^4 * ∑ u:Residue,f u*star (f u) := by
  calc
    _ = ∑ r:Residue,∑ u:Residue,∑ v:Residue,
      (f u*chi u r)*(star (f v)*star (chi v r)) := by
      apply Finset.sum_congr rfl
      intro r _
      unfold actualFourier
      rw [show star (∑ u:Residue,f u*chi u r) = ∑ u:Residue,star (f u*chi u r) by
        exact map_sum (starRingEnd ℂ) _ _,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [star_mul,mul_comm (star (chi v r))]
    _ = ∑ u:Residue,∑ r:Residue,∑ v:Residue,
      (f u*chi u r)*(star (f v)*star (chi v r)) := by rw [Finset.sum_comm]
    _ = ∑ u:Residue,∑ v:Residue,∑ r:Residue,
      (f u*star (f v))*(chi u r*star (chi v r)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = _ := by
      simp_rw [←Finset.mul_sum,actualChi_orthog,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      simp_rw [mul_comm _ ((M:ℂ)^4)]
      rw [Finset.mul_sum]

theorem actualParseval (f:Residue (M:=M)→ℂ):
    (∑ r:Residue,‖actualFourier f r‖^2)=(M:ℝ)^4*∑u:Residue,‖f u‖^2 := by
  apply Complex.ofReal_injective
  push_cast
  have h (z:ℂ) : ((‖z‖^2:ℝ):ℂ)=z*star z := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    exact mul_comm _ _
  have hh (z:ℂ): ((‖z‖:ℝ):ℂ)^2=z*star z := by exact_mod_cast h z
  simp_rw [hh]
  exact actualParseval_pair f

theorem actualUniformResidueBound (f:Residue (M:=M)→ℂ)(D:ℝ)(_hD:0≤D)
    (hf:∀ u,‖f u‖≤D/(M:ℝ)^4):
    (∑ r:Residue,‖actualFourier f r‖^2)≤D^2 := by
  rw [actualParseval]
  have hM:(M:ℝ)>0:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc
    _≤(M:ℝ)^4*∑u:Residue (M:=M),(D/(M:ℝ)^4)^2:=by
      apply mul_le_mul_of_nonneg_left _ (show 0≤(M:ℝ)^4 by positivity)
      exact Finset.sum_le_sum (fun u _=>pow_le_pow_left₀ (norm_nonneg _) (hf u) 2)
    _=D^2:=by
      unfold Residue
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
      field_simp


/-- Complete actual residue grouping of the Fourier probability
occurrences. The finite label X retains the literal digit history. -/
def groupedCoeff {X:Type*} [Fintype X]
    (res:X→Residue (M:=M))(c:X→ℝ)(z:X→ℂ)(u:Residue (M:=M)):ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x=>res x=u),(c x:ℂ)*z x

omit [NeZero M] in
theorem actualGroupedCoeff_bound {X:Type*}[Fintype X]
    (res:X→Residue (M:=M))(c:X→ℝ)(z:X→ℂ)(D:ℝ)(_hD:0≤D)
    (hc:∀ x,0≤c x)(hz:∀ x,‖z x‖≤D)
    (hu:∀ u,∑ x ∈ Finset.univ.filter (fun x=>res x=u),c x=1/(M:ℝ)^4)
    (u:Residue):
    ‖groupedCoeff res c z u‖≤D/(M:ℝ)^4 := by
  unfold groupedCoeff
  calc
    _≤∑ x ∈ Finset.univ.filter (fun x=>res x=u),‖(c x:ℂ)*z x‖:=norm_sum_le _ _
    _≤∑ x ∈ Finset.univ.filter (fun x=>res x=u),c x*D:=by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc x)]
      exact mul_le_mul_of_nonneg_left (hz x) (hc x)
    _=(1/(M:ℝ)^4)*D:=by rw [←Finset.sum_mul,hu]
    _=_:=by ring

theorem actualGroupedDerivative_Parseval {X:Type*}[Fintype X]
    (res:X→Residue (M:=M))(c:X→ℝ)(z:X→ℂ)(D:ℝ)(hD:0≤D)
    (hc:∀ x,0≤c x)(hz:∀ x,‖z x‖≤D)
    (hu:∀ u,∑ x ∈ Finset.univ.filter (fun x=>res x=u),c x=1/(M:ℝ)^4):
    (∑ r:Residue,‖actualFourier (groupedCoeff res c z) r‖^2)≤D^2 :=
  actualUniformResidueBound _ D hD (actualGroupedCoeff_bound res c z D hD hc hz hu)

/-- One digit at every radix gives the uniform residue distribution
already proved by actual alias bijection. Subsequent actual probability
digits use this convolution and cannot destroy uniformity. -/
theorem actualUniformResidue_convolve
    (f g:Residue (M:=M)→ℝ)
    (hf:∀ u,f u=1/(M:ℝ)^4)(hg:∑ u,g u=1)(u:Residue):
    (∑ v:Residue,f (u-v)*g v)=1/(M:ℝ)^4 := by
  simp_rw [hf]
  rw [←Finset.mul_sum,hg,mul_one]


/-- Literal digit occurrence Fourier sum; the independent residue is the
mixed-radix word with exactly one digit at every actual scale, and Y contains
only the additional centered-box factors. -/
theorem actualDigitResidue_uniform {Y:Type*}[Fintype Y]
    (shift:Y→Residue (M:=M))(w:Y→ℝ)(hw:∑ y,w y=1)(u:Residue):
    (∑ x ∈ Finset.univ.filter (fun x:Residue × Y=>x.1+shift x.2=u),
      w x.2/(M:ℝ)^4)=1/(M:ℝ)^4 := by
  classical
  rw [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ y:Y,w y/(M:ℝ)^4 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_eq_single (u-shift y)]
      · simp
      · intro b _ hb
        have hh:b+shift y≠u:=fun he=>hb (eq_sub_of_add_eq he)
        simp [hh]
      · simp
    _ = _ := by rw [←Finset.sum_div,hw]

theorem actualGroupedFourier_read {X:Type*}[Fintype X]
    (res:X→Residue (M:=M))(c:X→ℝ)(z:X→ℂ)(r:Residue):
    actualFourier (groupedCoeff res c z) r =
      ∑ x,(c x:ℂ)*z x*chi (res x) r := by
  classical
  unfold actualFourier groupedCoeff
  simp_rw [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [Finset.sum_ite_eq]

end
end OriginalActualAliasParseval
#print axioms OriginalActualAliasParseval.actualChar_conj
#print axioms OriginalActualAliasParseval.actualChi_pair
#print axioms OriginalActualAliasParseval.actualChar_sum
#print axioms OriginalActualAliasParseval.actualChi_orthog
#print axioms OriginalActualAliasParseval.actualParseval_pair
#print axioms OriginalActualAliasParseval.actualParseval
#print axioms OriginalActualAliasParseval.actualUniformResidueBound

#print axioms OriginalActualAliasParseval.actualGroupedCoeff_bound
#print axioms OriginalActualAliasParseval.actualGroupedDerivative_Parseval
#print axioms OriginalActualAliasParseval.actualUniformResidue_convolve

#print axioms OriginalActualAliasParseval.actualDigitResidue_uniform
#print axioms OriginalActualAliasParseval.actualGroupedFourier_read
