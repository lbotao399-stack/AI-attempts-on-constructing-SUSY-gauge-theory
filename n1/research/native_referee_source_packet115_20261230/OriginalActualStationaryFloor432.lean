import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Ring.GeomSum
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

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



/-! Literal original centered box ratio and its finite probability Fourier
expression, including the sin(q/2)=0 branch. -/
namespace OriginalActualBoxProbability
open scoped BigOperators
open Complex
noncomputable section

def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

def rawBox (M:ℕ)(q:ℝ):ℂ :=
  (∑ k ∈ Finset.range M, Complex.exp (I*(q:ℂ))^k)/(M:ℂ)

theorem actualBoxNorm (M:ℕ)(hM:0<M)(q:ℝ):
    ‖rawBox M q‖=|centeredBoxRatio M q| := by
  have hm:(M:ℝ)>0:=by exact_mod_cast hM
  have he (k:ℕ):Complex.exp (I*(q:ℂ))^k =
      Complex.exp (I*((k:ℝ)*q:ℝ)):=by
    rw [←Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  unfold rawBox centeredBoxRatio
  by_cases h:Real.sin (q/2)=0
  · have hx:Complex.exp (I*(q:ℂ))=1:=by
      have hh:=Complex.norm_exp_I_mul_ofReal_sub_one q
      rw [h,mul_zero,norm_zero,norm_eq_zero,sub_eq_zero] at hh
      exact hh
    simp [h,hx,show (M:ℂ)≠0 by exact_mod_cast hM.ne']
  · rw [if_neg h,norm_div,Complex.norm_natCast,abs_div,abs_mul,abs_of_pos hm]
    have hg:=congrArg norm (geom_sum_mul (Complex.exp (I*(q:ℂ))) M)
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal_sub_one,he M,
      Complex.norm_exp_I_mul_ofReal_sub_one] at hg
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hg
    have ha:|Real.sin (q/2)|≠0:=abs_ne_zero.mpr h
    apply (div_eq_div_iff (ne_of_gt hm) (mul_ne_zero (ne_of_gt hm) ha)).2
    nlinarith [hg]

theorem actualBoxNorm_le (M:ℕ)(hM:0<M)(q:ℝ):
    |centeredBoxRatio M q|≤1:=by
  rw [←actualBoxNorm M hM q]
  unfold rawBox
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hM : (0:ℝ)<M),one_mul]
  calc
    _≤∑ k ∈ Finset.range M, ‖Complex.exp (I*(q:ℂ))^k‖:=norm_sum_le _ _
    _ = _ := by simp [norm_pow, mul_comm I,Complex.norm_exp_ofReal_mul_I]

end
end OriginalActualBoxProbability

namespace OriginalActualBoxProbability
open scoped BigOperators
open Complex ZMod
open OriginalActualAliasParseval
noncomputable section
variable {M:ℕ}[NeZero M]

theorem actualFinResidue_val (k:Fin M):
    ((ZMod.finEquiv M) k).val=k.val := by
  cases M with
  | zero => exact Fin.elim0 k
  | succ n => rfl

theorem actualRawBoxResidue (q:ℝ):
    rawBox M q=(∑ u:ZMod M,Complex.exp (I*(q:ℂ))^u.val)/(M:ℂ):=by
  unfold rawBox
  congr 1
  calc
    _ = ∑ u:Fin M,Complex.exp (I*(q:ℂ))^u.val :=
      (Fin.sum_univ_eq_sum_range _ M).symm
    _ = ∑ u:ZMod M,Complex.exp (I*(q:ℂ))^u.val := by
      calc
        _ = ∑ k:Fin M,Complex.exp (I*(q:ℂ))^((ZMod.finEquiv M) k).val := by
          simp only [actualFinResidue_val]
        _ = _ := (ZMod.finEquiv M).toEquiv.sum_comp
          (fun u:ZMod M=>Complex.exp (I*(q:ℂ))^u.val)

theorem actualChar_mul_natval (u r:ZMod M):
    stdAddChar (u*r) =
      Complex.exp (I*((2*Real.pi*(u.val:ℝ)*(r.val:ℝ)/(M:ℝ)):ℝ)) := by
  calc
    _ = stdAddChar ((u.val*r.val:ℕ):ZMod M) := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    _ = _ := by
      rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast]
      push_cast
      congr 1
      ring

theorem actualBoxAlias_read (p:ℝ)(r:ZMod M):
    rawBox M ((p+2*Real.pi*r.val)/(M:ℝ)) =
      ∑ u:ZMod M, (Complex.exp (I*((p*u.val/(M:ℝ)):ℝ))/(M:ℂ))*stdAddChar (u*r):=by
  rw [actualRawBoxResidue,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Complex.exp_nat_mul,actualChar_mul_natval,div_mul_eq_mul_div,←Complex.exp_add]
  congr 1
  push_cast
  congr 1
  field_simp

def actualBoxCoeff (p:Fin 4→ℝ)(u:Residue (M:=M)):ℂ :=
  ∏ μ:Fin 4,Complex.exp (I*((p μ*(u μ).val/(M:ℝ)):ℝ))/(M:ℂ)

theorem actualFourAxisBoxRead (p:Fin 4→ℝ)(r:Residue (M:=M)):
    actualFourier (actualBoxCoeff p) r =
    ∏ μ:Fin 4,rawBox M ((p μ+2*Real.pi*(r μ).val)/(M:ℝ)) := by
  unfold actualFourier actualBoxCoeff chi
  simp_rw [actualBoxAlias_read]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [←Finset.prod_mul_distrib]

omit [NeZero M] in
theorem actualBoxCoeff_norm (p:Fin 4→ℝ)(u:Residue (M:=M)):
    ‖actualBoxCoeff p u‖=1/(M:ℝ)^4:=by
  unfold actualBoxCoeff
  rw [norm_prod]
  simp_rw [norm_div, mul_comm I,Complex.norm_exp_ofReal_mul_I,Complex.norm_natCast]
  simp

theorem actualBoxAlias_mass (p:Fin 4→ℝ):
    (∑ r:Residue (M:=M),(∏ μ:Fin 4,centeredBoxRatio M
         ((p μ+2*Real.pi*(r μ).val)/(M:ℝ)))^2) = 1:=by
  have hM:(M:ℝ)>0:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hpoint(r:Residue (M:=M)):
      ‖actualFourier (actualBoxCoeff p) r‖^2 =
      (∏ μ:Fin 4,centeredBoxRatio M ((p μ+2*Real.pi*(r μ).val)/(M:ℝ)))^2:=by
    rw [actualFourAxisBoxRead,norm_prod]
    simp_rw [actualBoxNorm M (Nat.pos_of_ne_zero (NeZero.ne M))]
    rw [←Finset.prod_pow,←Finset.prod_pow]
    simp only [sq_abs]
  simp_rw [←hpoint]
  rw [actualParseval]
  simp_rw [actualBoxCoeff_norm]
  unfold Residue
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
  field_simp

end
end OriginalActualBoxProbability

set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
open scoped Matrix BigOperators
namespace OriginalActualFlatGraph
open XuGap.ActualFiniteSU2OverlapU01
def vSq (v : Fin 4 → ℝ) : ℝ := ∑ μ, v μ ^ 2

def graphScale (v : Fin 4 → ℝ) : ℝ := 1+vSq v

theorem graphScale_pos (v : Fin 4 → ℝ) : 0 < graphScale v := by
  have h : 0 ≤ vSq v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  unfold graphScale
  linarith

noncomputable def aliasGramFactor (vf vc : Fin 4 → ℝ) (t : ℂ) : ℝ :=
  Complex.normSq t * graphScale vf / graphScale vc

theorem aliasGramFactor_nonneg (vf vc : Fin 4 → ℝ) (t : ℂ) :
    0 ≤ aliasGramFactor vf vc t :=
  div_nonneg (mul_nonneg (Complex.normSq_nonneg _) (graphScale_pos _).le)
    (graphScale_pos _).le

noncomputable def bareWeight (v : Fin 4 → ℝ) : ℝ := vSq v / graphScale v

theorem bareWeight_nonneg (v : Fin 4 → ℝ) : 0 ≤ bareWeight v :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (graphScale_pos _).le

noncomputable def stationaryAliasWeight {I : Type*} [Fintype I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) : ℝ :=
  L⁻¹ * ∑ i, w i * aliasGramFactor (vf i) vc (t i)

theorem stationaryAliasWeight_nonneg {I : Type*} [Fintype I]
    (L : ℝ) (vf : I → Fin 4 → ℝ) (vc : Fin 4 → ℝ)
    (t : I → ℂ) (w : I → ℝ) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ stationaryAliasWeight L vf vc t w :=
  mul_nonneg (inv_nonneg.mpr hL.le) (Finset.sum_nonneg
    (fun i _ => mul_nonneg (hw i) (aliasGramFactor_nonneg _ _ _)))

abbrev Momentum := Fin 4 → ℝ

def historyWidth (ratio : ℕ → ℕ) (s N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico s N, ratio j

noncomputable def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

noncomputable def centeredBox (M : ℕ) (q : Momentum) : ℝ :=
  ∏ μ, centeredBoxRatio M (q μ)

noncomputable def aliasMomentum (M : ℕ) (p : Momentum) (l : Fin 4 → Fin M) :
    Momentum :=
  fun μ => (p μ + 2*Real.pi*(l μ).val)/(M:ℝ)

noncomputable def wilsonK (q : Momentum) : ℝ :=
  -1 + ∑ μ, (1-Real.cos (q μ))

noncomputable def wilsonOmegaSq (q : Momentum) : ℝ :=
  wilsonK q^2 + ∑ μ, Real.sin (q μ)^2

noncomputable def historyFilter (ratio order : ℕ → ℕ) (s N : ℕ)
    (q : Momentum) : ℝ :=
  ∏ j ∈ Finset.Ico s N,
    centeredBox (ratio j) (fun μ => (historyWidth ratio (j+1) N : ℝ)*q μ) ^ order j

noncomputable def historyVector (ratio order : ℕ → ℕ) (s N : ℕ)
    (p : Momentum) : Momentum :=
  let M := historyWidth ratio s N
  fun μ => (M:ℝ)⁻¹ * ∑ l : Fin 4 → Fin M,
    (historyFilter ratio order s N (aliasMomentum M p l))^2 *
      (Real.sin (aliasMomentum M p l μ)/
        (Real.sqrt (wilsonOmegaSq (aliasMomentum M p l)) +
            wilsonK (aliasMomentum M p l)))

noncomputable def historyT (ratio order : ℕ → ℕ) (s : ℕ)
    (p : Momentum) (l : Fin 4 → Fin (ratio s)) : ℂ :=
  (Real.sqrt ((ratio s : ℝ)⁻¹) *
    centeredBox (ratio s) (aliasMomentum (ratio s) p l)^order s : ℝ)

theorem historyWidth_bare (ratio : ℕ → ℕ) (N : ℕ) :
    historyWidth ratio N N = 1 := by simp [historyWidth]

theorem historyFilter_bare (ratio order : ℕ → ℕ) (N : ℕ)
    (q : Momentum) : historyFilter ratio order N N q = 1 := by simp [historyFilter]

theorem historyVector_bare (ratio order : ℕ → ℕ) (N : ℕ) (p : Momentum)
    (μ : Fin 4) :
    historyVector ratio order N N p μ =
      Real.sin (p μ)/(Real.sqrt (wilsonOmegaSq p)+wilsonK p) := by
  unfold historyVector
  have hm : historyWidth ratio N N = 1 := historyWidth_bare ratio N
  have hall (l : Fin 4 → Fin (historyWidth ratio N N)) :
      aliasMomentum (historyWidth ratio N N) p l = p := by
    funext ν
    have hv : (l ν).val = 0 := by
      have hb := (l ν).isLt
      omega
    unfold aliasMomentum
    simp [hv,hm]
  simp [historyFilter_bare, hall, hm]

noncomputable def actualHistoryWeight (ratio order : ℕ → ℕ) (N : ℕ) :
    ℕ → Momentum → ℝ
  | 0, p => bareWeight (historyVector ratio order N N p)
  | k+1, p =>
    let s := N-(k+1)
    stationaryAliasWeight (ratio s : ℝ)
      (fun l : Fin 4 → Fin (ratio s) =>
        historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l))
      (historyVector ratio order s N p)
      (historyT ratio order s p)
      (fun l => actualHistoryWeight ratio order N k (aliasMomentum (ratio s) p l))

theorem actualHistoryWeight_nonneg (ratio order : ℕ → ℕ) (N : ℕ)
    (hr : ∀ j, 0 < ratio j) (k : ℕ) (p : Momentum) :
    0 ≤ actualHistoryWeight ratio order N k p := by
  induction k generalizing p with
  | zero => exact bareWeight_nonneg _
  | succ k ih =>
    rw [actualHistoryWeight]
    apply stationaryAliasWeight_nonneg
    · exact_mod_cast hr _
    · intro l
      exact ih _

theorem centeredBoxRatio_periodic (M : ℕ) (hM : Odd M) (q : ℝ) :
    centeredBoxRatio M (q+2*Real.pi) = centeredBoxRatio M q := by
  have h1 : Real.sin ((q+2*Real.pi)/2) = -Real.sin (q/2) := by
    rw [show (q+2*Real.pi)/2=q/2+Real.pi by ring, Real.sin_add_pi]
  have h2 : Real.sin ((M:ℝ)*(q+2*Real.pi)/2) =
      -Real.sin ((M:ℝ)*q/2) := by
    rw [show (M:ℝ)*(q+2*Real.pi)/2=(M:ℝ)*q/2+(M:ℝ)*Real.pi by ring,
      Real.sin_add_nat_mul_pi, hM.neg_one_pow]
    ring
  unfold centeredBoxRatio
  rw [h1,h2]
  by_cases h : Real.sin (q/2)=0 <;> simp [h]

theorem historyWidth_pos (ratio : ℕ → ℕ) (s N : ℕ) (hr : ∀ j,0<ratio j) :
    0 < historyWidth ratio s N := by
  unfold historyWidth
  exact Finset.prod_pos (fun j _ => hr j)

def adjacentAliasEquiv (L M : ℕ) :
    ((Fin 4 → Fin L) × (Fin 4 → Fin M)) ≃ (Fin 4 → Fin (M*L)) where
  toFun u := fun μ => finProdFinEquiv (u.2 μ,u.1 μ)
  invFun z := (fun μ => (finProdFinEquiv.symm (z μ)).2,
    fun μ => (finProdFinEquiv.symm (z μ)).1)
  left_inv u := by
    apply Prod.ext <;> funext μ <;> simp
  right_inv z := by
    funext μ
    exact finProdFinEquiv.apply_symm_apply (z μ)

theorem actualAdjacentAlias (L M : ℕ) (hL:0<L)(hM:0<M)
    (p:Momentum)(l:Fin 4→Fin L)(r:Fin 4→Fin M) :
    aliasMomentum M (aliasMomentum L p l) r =
      aliasMomentum (M*L) p (adjacentAliasEquiv L M (l,r)) := by
  funext μ
  unfold aliasMomentum
  change ( (p μ+2*Real.pi*(l μ).val)/(L:ℝ)+2*Real.pi*(r μ).val)/(M:ℝ) =
    (p μ+2*Real.pi*((l μ).val+L*(r μ).val:ℕ))/(M*L:ℕ)
  push_cast
  have hLc:(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hMc:(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  field_simp
  ring

theorem actualAliasSumNest (L M : ℕ) (hL:0<L)(hM:0<M)
    (p:Momentum)(f:Momentum→ℝ):
    (∑ u:Fin 4→Fin (M*L),f (aliasMomentum (M*L) p u)) =
      ∑ l:Fin 4→Fin L,∑ r:Fin 4→Fin M,f (aliasMomentum M (aliasMomentum L p l) r) := by
  calc
    _ = ∑ u:(Fin 4→Fin L)×(Fin 4→Fin M),f (aliasMomentum (M*L) p (adjacentAliasEquiv L M u)) :=
      ((adjacentAliasEquiv L M).sum_comp (fun u=>f (aliasMomentum (M*L) p u))).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [←actualAdjacentAlias L M hL hM p]

theorem centeredBoxRatio_periodic_nat (L:ℕ)(ho:Odd L)(q:ℝ)(r:ℕ):
    centeredBoxRatio L (q+2*Real.pi*r)=centeredBoxRatio L q := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show q+2*Real.pi*(r+1:ℕ)=(q+2*Real.pi*r)+2*Real.pi by push_cast; ring,
      centeredBoxRatio_periodic L ho,ih]

theorem actualFilter_step (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)(q:Momentum):
    historyFilter ratio order s N q =
      centeredBox (ratio s) (fun μ => (historyWidth ratio (s+1) N:ℝ)*q μ)^order s *
        historyFilter ratio order (s+1) N q := by
  unfold historyFilter
  rw [Finset.prod_eq_prod_Ico_succ_bot hs]

theorem actualWidth_step (ratio:ℕ→ℕ)(s N:ℕ)(hs:s<N):
    historyWidth ratio s N=historyWidth ratio (s+1) N*ratio s := by
  unfold historyWidth
  rw [Finset.prod_eq_prod_Ico_succ_bot hs,mul_comm]

theorem actualFilter_nested (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)
    (hr:∀ j,0<ratio j)(ho:Odd (ratio s))
    (p:Momentum)(l:Fin 4→Fin (ratio s))
    (r:Fin 4→Fin (historyWidth ratio (s+1) N)):
    historyFilter ratio order s N
        (aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r) =
      centeredBox (ratio s) (aliasMomentum (ratio s) p l)^order s *
        historyFilter ratio order (s+1) N
          (aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r) := by
  rw [actualFilter_step ratio order s N hs]
  congr 2
  unfold centeredBox
  apply Finset.prod_congr rfl
  intro μ _
  have hM:(historyWidth ratio (s+1) N:ℝ)≠0:=by
    exact_mod_cast (historyWidth_pos ratio (s+1) N hr).ne'
  dsimp only
  rw [show (historyWidth ratio (s+1) N:ℝ) *
      aliasMomentum (historyWidth ratio (s+1) N) (aliasMomentum (ratio s) p l) r μ =
        aliasMomentum (ratio s) p l μ + 2*Real.pi*(r μ).val by
      unfold aliasMomentum
      field_simp, centeredBoxRatio_periodic_nat _ ho]

noncomputable def bareMomentumVector (p:Momentum):Momentum :=
  fun μ=>Real.sin (p μ)/(Real.sqrt (wilsonOmegaSq p)+wilsonK p)

noncomputable def actualHistoryA (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum):ℝ :=
  let M := historyWidth ratio s N
  ((M:ℝ)⁻¹)^2 * ∑ l:Fin 4→Fin M,
    historyFilter ratio order s N (aliasMomentum M p l)^2 *
      vSq (bareMomentumVector (aliasMomentum M p l))

theorem actualHistoryA_bare (ratio order:ℕ→ℕ)(N:ℕ)(p:Momentum):
    actualHistoryA ratio order N N p =
      vSq (historyVector ratio order N N p) := by
  unfold actualHistoryA
  have hm : historyWidth ratio N N = 1 := historyWidth_bare ratio N
  have hall (l : Fin 4 → Fin (historyWidth ratio N N)) :
      aliasMomentum (historyWidth ratio N N) p l = p := by
    funext ν
    have hv : (l ν).val = 0 := by have hb := (l ν).isLt; omega
    unfold aliasMomentum
    simp [hv,hm]
  simp only [hall,historyFilter_bare,one_pow,one_mul,hm,Nat.cast_one,inv_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,one_pow,
    one_nsmul]
  congr 1
  funext μ
  exact (historyVector_bare ratio order N p μ).symm

theorem actualHistoryA_step (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)
    (hr:∀ j,0<ratio j)(ho:Odd (ratio s))(p:Momentum):
    actualHistoryA ratio order s N p =
      ((ratio s:ℝ)⁻¹)^2*∑ l:Fin 4→Fin (ratio s),
      centeredBox (ratio s) (aliasMomentum (ratio s) p l)^(2*order s) *
        actualHistoryA ratio order (s+1) N (aliasMomentum (ratio s) p l) := by
  unfold actualHistoryA
  rw [actualWidth_step ratio s N hs]
  dsimp only
  rw [actualAliasSumNest (ratio s) (historyWidth ratio (s+1) N)
    (hr s) (historyWidth_pos ratio (s+1) N hr) p
    (fun q=>historyFilter ratio order s N q^2*vSq (bareMomentumVector q))]
  simp_rw [actualFilter_nested ratio order s N hs hr ho]
  push_cast
  rw [mul_inv_rev,mul_pow]
  simp_rw [show 2*order s=order s*2 by omega,pow_mul,mul_pow]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem actualHistoryT_normSq (ratio order:ℕ→ℕ)(s:ℕ)(p:Momentum)
    (l:Fin 4→Fin (ratio s)):
    Complex.normSq (historyT ratio order s p l) =
      (ratio s:ℝ)⁻¹ * centeredBox (ratio s) (aliasMomentum (ratio s) p l)^(2*order s) := by
  unfold historyT
  rw [Complex.normSq_ofReal,←pow_two,mul_pow,Real.sq_sqrt (by positivity),←pow_mul]
  congr 2
  omega

theorem actualHistoryWeight_direct (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(k:ℕ)(hk:k≤N)(p:Momentum):
    actualHistoryWeight ratio order N k p *
        graphScale (historyVector ratio order (N-k) N p) =
      actualHistoryA ratio order (N-k) N p := by
  induction k generalizing p with
  | zero =>
    simp only [Nat.sub_zero,actualHistoryWeight,bareWeight,actualHistoryA_bare]
    field_simp [(graphScale_pos _).ne']
  | succ k ih =>
    let s := N-(k+1)
    have hs:s<N:=by dsimp [s]; omega
    have hnext:s+1=N-k:=by dsimp [s]; omega
    have hkc:k≤N:=by omega
    rw [actualHistoryWeight]
    change (stationaryAliasWeight (ratio s:ℝ)
      (fun l=>historyVector ratio order (s+1) N (aliasMomentum (ratio s) p l))
      (historyVector ratio order s N p) (historyT ratio order s p)
      (fun l=>actualHistoryWeight ratio order N k (aliasMomentum (ratio s) p l))) *
      graphScale (historyVector ratio order s N p) = actualHistoryA ratio order s N p
    rw [actualHistoryA_step ratio order s N hs hr (ho s)]
    unfold stationaryAliasWeight aliasGramFactor
    rw [mul_assoc,Finset.sum_mul]
    simp_rw [actualHistoryT_normSq]
    rw [pow_two]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hread := ih hkc (aliasMomentum (ratio s) p l)
    rw [←hnext] at hread
    rw [←hread]
    field_simp [(graphScale_pos _).ne']

end OriginalActualFlatGraph

namespace OriginalActualFlatGraph
open OriginalActualAliasParseval
noncomputable section
open scoped BigOperators
theorem actualCenteredBox_abs_le (M:ℕ)(hM:0<M)(q:Momentum):
    |centeredBox M q|≤1:=by
  unfold centeredBox
  rw [Finset.abs_prod]
  apply Finset.prod_le_one
  · intro μ _
    exact abs_nonneg _
  · intro μ _
    exact OriginalActualBoxProbability.actualBoxNorm_le M hM (q μ)

theorem actualCenteredBox_alias_mass (M:ℕ)(hM:0<M)(p:Momentum):
    (∑ l:Fin 4→Fin M,centeredBox M (aliasMomentum M p l)^2)=1:=by
  haveI : NeZero M := ⟨hM.ne'⟩
  let e:(Fin 4→Fin M) ≃ Residue (M:=M) :=
    Equiv.piCongrRight (fun _=>(ZMod.finEquiv M).toEquiv)
  have he (u:Fin 4→Fin M)(μ:Fin 4):((e u) μ).val=(u μ).val:=
    OriginalActualBoxProbability.actualFinResidue_val (u μ)
  rw [←OriginalActualBoxProbability.actualBoxAlias_mass (M:=M) p]
  simpa only [centeredBox,aliasMomentum,he,centeredBoxRatio,
    OriginalActualBoxProbability.centeredBoxRatio] using
    (e.sum_comp (fun r:Residue (M:=M)=>
      (∏ μ:Fin 4,OriginalActualBoxProbability.centeredBoxRatio M
        ((p μ+2*Real.pi*(r μ).val)/(M:ℝ)))^2))

def actualHistoryFilterMass (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum):ℝ:=
  ∑ l:Fin 4→Fin (historyWidth ratio s N),
    historyFilter ratio order s N (aliasMomentum (historyWidth ratio s N) p l)^2

theorem actualHistoryFilterMass_step (ratio order:ℕ→ℕ)(s N:ℕ)(hs:s<N)
    (hr:∀ j,0<ratio j)(ho:Odd (ratio s))(p:Momentum):
    actualHistoryFilterMass ratio order s N p=
      ∑ l:Fin 4→Fin (ratio s),
        centeredBox (ratio s) (aliasMomentum (ratio s) p l)^(2*order s)*
        actualHistoryFilterMass ratio order (s+1) N (aliasMomentum (ratio s) p l):=by
  unfold actualHistoryFilterMass
  rw [actualWidth_step ratio s N hs]
  rw [actualAliasSumNest (ratio s) (historyWidth ratio (s+1) N)
      (hr s) (historyWidth_pos ratio (s+1) N hr) p
      (fun q=>historyFilter ratio order s N q^2)]
  simp_rw [actualFilter_nested ratio order s N hs hr ho]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_pow,show 2*order s=order s*2 by omega,pow_mul]

theorem actualHistoryFilterMass_le (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(hp:∀ j,0<order j)
    (k:ℕ)(hk:k≤N)(p:Momentum):
    actualHistoryFilterMass ratio order (N-k) N p≤1:=by
  induction k generalizing p with
  | zero =>
    simp [actualHistoryFilterMass,historyWidth_bare,historyFilter_bare]
  | succ k ih =>
    let s:=N-(k+1)
    have hs:s<N:=by dsimp [s]; omega
    have hc:k≤N:=by omega
    have hn:s+1=N-k:=by dsimp [s]; omega
    change actualHistoryFilterMass ratio order s N p≤1
    rw [actualHistoryFilterMass_step ratio order s N hs hr (ho s),hn,
      ←actualCenteredBox_alias_mass (ratio s) (hr s) p]
    apply Finset.sum_le_sum
    intro l _
    let q:=aliasMomentum (ratio s) p l
    have hb:|centeredBox (ratio s) q|≤1:=
      actualCenteredBox_abs_le _ (hr s) q
    have hpow:0≤centeredBox (ratio s) q^(2*order s):=by
      rw [pow_mul]
      positivity
    calc
      _≤centeredBox (ratio s) q^(2*order s)*1:=
        mul_le_mul_of_nonneg_left (ih hc q) hpow
      _≤centeredBox (ratio s) q^2:=by
        rw [mul_one]
        have he (n:ℕ):centeredBox (ratio s) q^(2*n)=|centeredBox (ratio s) q|^(2*n):=by
          rw [pow_mul,pow_mul,sq_abs]
        have h1:=he 1
        simp only [mul_one] at h1
        rw [he (order s),h1]
        exact pow_le_pow_of_le_one (abs_nonneg _) hb (by have:=hp s;omega)

end
end OriginalActualFlatGraph

namespace OriginalActualFlatGraph
open scoped BigOperators
noncomputable section
theorem actualAliasVector_Cauchy {I:Type*}[Fintype I]
    (h:I→ℝ)(u:I→Momentum)(hmass:∑ l,h l^2≤1):
    vSq (fun μ=>∑ l,h l^2*u l μ) ≤ ∑ l,h l^2*vSq (u l) := by
  unfold vSq
  calc
    _ ≤ ∑ μ:Fin 4,(∑ l:I,h l^2)*(∑ l:I,h l^2*(u l μ)^2) := by
      apply Finset.sum_le_sum
      intro μ _
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro l _
        positivity
      · intro l _
        positivity
      · intro l _
        ring_nf
        rfl
    _ ≤ ∑ μ:Fin 4,∑ l:I,h l^2*(u l μ)^2 := by
      apply Finset.sum_le_sum
      intro μ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hmass (show 0≤∑ l:I,h l^2*(u l μ)^2 by exact Finset.sum_nonneg (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

theorem actualHistoryA_nonneg (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum):
    0≤actualHistoryA ratio order s N p := by
  unfold actualHistoryA vSq
  dsimp only
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l _=>mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun μ _=>sq_nonneg _))

theorem actualHistoryV_le_A (ratio order:ℕ→ℕ)(s N:ℕ)(p:Momentum)
    (hMass:∑ l:Fin 4→Fin (historyWidth ratio s N),
      historyFilter ratio order s N (aliasMomentum (historyWidth ratio s N) p l)^2≤1):
    vSq (historyVector ratio order s N p)≤actualHistoryA ratio order s N p := by
  let M:=historyWidth ratio s N
  let h:=fun l:Fin 4→Fin M=>historyFilter ratio order s N (aliasMomentum M p l)
  let u:=fun l:Fin 4→Fin M=>fun μ:Fin 4=>(M:ℝ)⁻¹*bareMomentumVector (aliasMomentum M p l) μ
  have hc:=actualAliasVector_Cauchy h u hMass
  have hv:historyVector ratio order s N p=fun μ=>∑ l,h l^2*u l μ := by
    funext μ
    unfold historyVector h u bareMomentumVector
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have ha:actualHistoryA ratio order s N p=∑ l,h l^2*vSq (u l) := by
    unfold actualHistoryA
    dsimp only [h,u,M]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    unfold vSq
    simp_rw [mul_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    ring
  rw [hv,ha]
  exact hc

theorem actualHistoryWeight_positive_lower (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(k:ℕ)(hk:k≤N)(p:Momentum)
    (hMass:∑ l:Fin 4→Fin (historyWidth ratio (N-k) N),
      historyFilter ratio order (N-k) N
        (aliasMomentum (historyWidth ratio (N-k) N) p l)^2≤1):
    actualHistoryA ratio order (N-k) N p /
      (1+actualHistoryA ratio order (N-k) N p) ≤ actualHistoryWeight ratio order N k p := by
  have hA:=actualHistoryA_nonneg ratio order (N-k) N p
  have hw:=actualHistoryWeight_nonneg ratio order N hr k p
  have hv:=actualHistoryV_le_A ratio order (N-k) N p hMass
  have hread:=actualHistoryWeight_direct ratio order N hr ho k hk p
  unfold graphScale at hread
  apply (div_le_iff₀ (by linarith : 0<1+actualHistoryA ratio order (N-k) N p)).2
  rw [←hread]
  exact mul_le_mul_of_nonneg_left (by linarith) hw


theorem actualHistoryWeight_generated_lower (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(hp:∀ j,0<order j)
    (k:ℕ)(hk:k≤N)(p:Momentum):
    actualHistoryA ratio order (N-k) N p /
      (1+actualHistoryA ratio order (N-k) N p) ≤ actualHistoryWeight ratio order N k p :=
  actualHistoryWeight_positive_lower ratio order N hr ho k hk p
    (actualHistoryFilterMass_le ratio order N hr ho hp k hk p)

theorem actualHistoryV_generated_le (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,0<ratio j)(ho:∀ j,Odd (ratio j))(hp:∀ j,0<order j)
    (k:ℕ)(hk:k≤N)(p:Momentum):
    vSq (historyVector ratio order (N-k) N p) ≤ actualHistoryA ratio order (N-k) N p :=
  actualHistoryV_le_A ratio order (N-k) N p
    (actualHistoryFilterMass_le ratio order N hr ho hp k hk p)

end
end OriginalActualFlatGraph

namespace OriginalActualPrincipalFilter
open Real
noncomputable section

def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

theorem actualBox_even (M:ℕ)(q:ℝ):
    centeredBoxRatio M (-q)=centeredBoxRatio M q:=by
  unfold centeredBoxRatio
  rw [show -q/2= -(q/2) by ring,Real.sin_neg]
  by_cases h:Real.sin (q/2)=0
  · simp [h]
  · rw [if_neg (neg_ne_zero.mpr h),if_neg h]
    rw [show (M:ℝ)*(-q)/2= -((M:ℝ)*q/2) by ring,Real.sin_neg]
    ring

theorem actualPrincipalBox_lower (M:ℕ)(hM:0<M)(q:ℝ)
    (hq:0≤q)(hp:(M:ℝ)*q/2≤Real.pi/2):
    2/Real.pi≤centeredBoxRatio M q:=by
  have hm:(M:ℝ)≥1:=by exact_mod_cast hM
  by_cases h0:q=0
  · have hpi:2≤Real.pi:=Real.two_le_pi
    simp [h0,centeredBoxRatio]
    exact (div_le_iff₀ Real.pi_pos).2 (by linarith)
  · have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h0)
    have hy:0<(M:ℝ)*q/2:=by positivity
    have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    unfold centeredBoxRatio
    rw [if_neg hs.ne']
    apply (le_div_iff₀ (by positivity)).2
    have hd:(M:ℝ)*Real.sin (q/2)≤(M:ℝ)*q/2:=by
      nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤q/2 by positivity)) (by positivity : 0≤(M:ℝ))]
    exact le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) (Real.mul_le_sin hy.le hp)

theorem actualPrincipalBox_quadratic (M:ℕ)(hM:0<M)(q:ℝ)
    (hq:0≤q)(hp:(M:ℝ)*q/2≤Real.pi/2):
    1-((M:ℝ)*q/2)^2/6≤centeredBoxRatio M q:=by
  have hm:(M:ℝ)≥1:=by exact_mod_cast hM
  by_cases h0:q=0
  · simp [h0,centeredBoxRatio]
  · have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h0)
    have hy:0<(M:ℝ)*q/2:=by positivity
    have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    unfold centeredBoxRatio
    rw [if_neg hs.ne']
    apply (le_div_iff₀ (by positivity)).2
    have hd:(M:ℝ)*Real.sin (q/2)≤(M:ℝ)*q/2:=by
      nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤q/2 by positivity)) (by positivity : 0≤(M:ℝ))]
    have hcoef:0≤1-((M:ℝ)*q/2)^2/6:=by
      have hylt:(M:ℝ)*q/2≤2:=by linarith [Real.pi_lt_four]
      nlinarith [sq_nonneg ((M:ℝ)*q/2),
        mul_nonneg (sub_nonneg.mpr hylt) (show 0≤2+(M:ℝ)*q/2 by positivity)]
    calc
      _≤(1-((M:ℝ)*q/2)^2/6)*((M:ℝ)*q/2):=mul_le_mul_of_nonneg_left hd hcoef
      _=(M:ℝ)*q/2-((M:ℝ)*q/2)^3/6:=by ring
      _≤_:=Real.sin_ge_sub_cube hy.le

end
end OriginalActualPrincipalFilter

namespace OriginalActualPrincipalFilter
open Real
noncomputable section

theorem actualBox_absArgument (M:ℕ)(q:ℝ):
    centeredBoxRatio M q=centeredBoxRatio M |q|:=by
  by_cases h:0≤q
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h),actualBox_even]

theorem actualExp_le_one_sub (d:ℝ)(hd:0≤d)(hhalf:d≤1/2):
    Real.exp (-2*d)≤1-d:=by
  have hp:0<1+2*d:=by linarith
  calc
    _=1/Real.exp (2*d):=by rw [show -2*d= -(2*d) by ring,Real.exp_neg,one_div]
    _≤1/(1+2*d):=one_div_le_one_div_of_le hp (by linarith [Real.add_one_le_exp (2*d)])
    _≤_ := (div_le_iff₀ hp).2 (by nlinarith [mul_nonneg hd (show 0≤1-2*d by linarith)])

theorem actualPrincipalBox_exp (M:ℕ)(hM:0<M)(q:ℝ)(k:ℕ)(hk:0<k)
    (h:(M:ℝ)*|q|/2≤2/(3:ℝ)^k)
    (hp:(M:ℝ)*|q|/2≤Real.pi/2):
    Real.exp (-2/(9:ℝ)^k)≤centeredBoxRatio M q:=by
  rw [actualBox_absArgument]
  have hd:0≤1/(9:ℝ)^k:=by positivity
  have hhalf:1/(9:ℝ)^k≤1/2:=by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
    calc
      2≤(9:ℝ)^1:=by norm_num
      _≤_:=pow_le_pow_right₀ (by norm_num) hk
  have hsq:((M:ℝ)*|q|/2)^2≤(2/(3:ℝ)^k)^2:=
    pow_le_pow_left₀ (by positivity) h 2
  have hprice:((M:ℝ)*|q|/2)^2/6≤1/(9:ℝ)^k:=by
    have he: (2/(3:ℝ)^k)^2=4/(9:ℝ)^k:=by
      rw [div_pow,←pow_mul,show k*2=2*k by omega,pow_mul]
      norm_num
    rw [he,show 4/(9:ℝ)^k=4*(1/(9:ℝ)^k) by ring] at hsq
    linarith
  calc
    _=Real.exp (-2*(1/(9:ℝ)^k)):=by congr 1;ring
    _≤1-1/(9:ℝ)^k:=actualExp_le_one_sub _ hd hhalf
    _≤1-((M:ℝ)*|q|/2)^2/6:=by linarith
    _≤_:=actualPrincipalBox_quadratic M hM _ (abs_nonneg _) hp

end
end OriginalActualPrincipalFilter

namespace OriginalActualFlatGraph
open scoped BigOperators
open Real
noncomputable section

theorem actualWidth_split (ratio:ℕ→ℕ)(s j N:ℕ)(hs:s≤j)(hj:j≤N):
    historyWidth ratio s N = historyWidth ratio s j * historyWidth ratio j N:=by
  unfold historyWidth
  exact (Finset.prod_Ico_consecutive ratio hs hj).symm

theorem actualWidth_ge_three_power (ratio:ℕ→ℕ)(hr:∀ j,3≤ratio j)(s j:ℕ):
    3^(j-s)≤historyWidth ratio s j:=by
  unfold historyWidth
  calc
    _=∏ k ∈ Finset.Ico s j,(3:ℕ):=by simp
    _≤_:=Finset.prod_le_prod' (fun k _=>hr k)

def principalMomentum (ratio:ℕ→ℕ)(s N:ℕ)(p:Momentum):Momentum:=
  fun μ=>p μ/(historyWidth ratio s N:ℝ)

theorem actualPrincipalAngle (ratio:ℕ→ℕ)(hr:∀ j,3≤ratio j)(s j N:ℕ)
    (hs:s≤j)(hj:j<N)(p:Momentum)(μ:Fin 4):
    (ratio j:ℝ)*|(historyWidth ratio (j+1) N:ℝ)*principalMomentum ratio s N p μ|/2 =
      |p μ|/(2*(historyWidth ratio s j:ℝ)):=by
  have hr':∀ j,0<ratio j:=fun j=>by have:=hr j;omega
  have hW:(historyWidth ratio s j:ℝ)≠0:=by exact_mod_cast (historyWidth_pos ratio s j hr').ne'
  have hM:(historyWidth ratio (j+1) N:ℝ)≠0:=by exact_mod_cast (historyWidth_pos ratio (j+1) N hr').ne'
  have hL:(ratio j:ℝ)≠0:=by exact_mod_cast (hr' j).ne'
  unfold principalMomentum
  rw [abs_mul,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤historyWidth ratio (j+1) N),
    abs_of_nonneg (by positivity : (0:ℝ)≤historyWidth ratio s N)]
  rw [actualWidth_split ratio s j N hs hj.le,actualWidth_step ratio j N hj]
  push_cast
  field_simp

theorem actualPrincipalAngle_bounds (ratio:ℕ→ℕ)(hr:∀ j,3≤ratio j)(s j N:ℕ)
    (hs:s≤j)(hj:j<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)(μ:Fin 4):
    (ratio j:ℝ)*|(historyWidth ratio (j+1) N:ℝ)*principalMomentum ratio s N p μ|/2
        ≤2/(3:ℝ)^(j-s) ∧
    (ratio j:ℝ)*|(historyWidth ratio (j+1) N:ℝ)*principalMomentum ratio s N p μ|/2
        ≤Real.pi/2:=by
  rw [actualPrincipalAngle ratio hr s j N hs hj p μ]
  have hW:(3:ℝ)^(j-s)≤historyWidth ratio s j:=by
    exact_mod_cast actualWidth_ge_three_power ratio hr s j
  have hM:0<(historyWidth ratio s j:ℝ):=lt_of_lt_of_le (by positivity) hW
  have hW1:1≤(historyWidth ratio s j:ℝ):=
    le_trans (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) hW
  constructor
  · calc
      _≤4/(2*(historyWidth ratio s j:ℝ)):=
        div_le_div_of_nonneg_right (le_trans (hp μ) Real.pi_lt_four.le) (by positivity)
      _=2/(historyWidth ratio s j:ℝ):=by ring
      _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity) hW
  · calc
      _≤Real.pi/(2*(historyWidth ratio s j:ℝ)):=
        div_le_div_of_nonneg_right (hp μ) (by positivity)
      _≤_:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)

theorem actualPrincipalFirstFactor (ratio order:ℕ→ℕ)(hr:∀ j,3≤ratio j)(s N:ℕ)
    (hs:s<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi):
    (2/Real.pi)^(4*order s)≤
      centeredBox (ratio s) (fun μ=>(historyWidth ratio (s+1) N:ℝ)*
        principalMomentum ratio s N p μ)^order s:=by
  unfold centeredBox
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show (2/Real.pi)^4 = ∏ μ:Fin 4,(2/Real.pi) by simp [div_pow]]
  apply Finset.prod_le_prod
  · intro μ _
    positivity
  · intro μ _
    rw [show centeredBoxRatio (ratio s) ((historyWidth ratio (s+1) N:ℝ)*
          principalMomentum ratio s N p μ) =
        OriginalActualPrincipalFilter.centeredBoxRatio (ratio s) ((historyWidth ratio (s+1) N:ℝ)*
          principalMomentum ratio s N p μ) by rfl,
      OriginalActualPrincipalFilter.actualBox_absArgument]
    exact OriginalActualPrincipalFilter.actualPrincipalBox_lower _
      (by have:=hr s;omega) _ (abs_nonneg _)
      (actualPrincipalAngle_bounds ratio hr s s N le_rfl hs p hp μ).2

theorem actualPrincipalTailFactor (ratio order:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s j N:ℕ)(hs:s<j)(hj:j<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi):
    Real.exp (-8*(order j:ℝ)/(9:ℝ)^(j-s)) ≤
      centeredBox (ratio j) (fun μ=>(historyWidth ratio (j+1) N:ℝ)*
        principalMomentum ratio s N p μ)^order j:=by
  have he:Real.exp (-8*(order j:ℝ)/(9:ℝ)^(j-s))=
    (Real.exp (-2/(9:ℝ)^(j-s))^4)^order j:=by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [he]
  apply pow_le_pow_left₀ (by positivity)
  unfold centeredBox
  rw [show Real.exp (-2/(9:ℝ)^(j-s))^4 = ∏ μ:Fin 4,Real.exp (-2/(9:ℝ)^(j-s)) by simp]
  apply Finset.prod_le_prod
  · intro μ _
    positivity
  · intro μ _
    exact OriginalActualPrincipalFilter.actualPrincipalBox_exp _
      (by have:=hr j;omega) _ _ (by omega)
      (actualPrincipalAngle_bounds ratio hr s j N hs.le hj p hp μ).1
      (actualPrincipalAngle_bounds ratio hr s j N hs.le hj p hp μ).2

end
end OriginalActualFlatGraph

namespace OriginalActualFlatGraph
open scoped BigOperators
open Real
noncomputable section

theorem actualOrderGrowth (m k:ℕ): m+k≤(m+1)*3^k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,←mul_assoc]
    have hp:0<(m+1)*3^k:=by positivity
    omega

theorem actualGeomTail_sum (s N:ℕ):
    (∑ j ∈ Finset.Ico (s+1) N,1/(3:ℝ)^(j-s))≤1/2:=by
  rw [Finset.sum_Ico_eq_sum_range]
  calc
    _ = (∑ x ∈ Finset.range (N-(s+1)),(1/3:ℝ)^x)*(1/3) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [show s+1+x-s=x+1 by omega,←one_div_pow,pow_succ]
    _≤_:=by
      have h:=geom_sum_mul_neg (1/3:ℝ) (N-(s+1))
      have hn:0≤(1/3:ℝ)^(N-(s+1)):=by positivity
      norm_num at h ⊢
      linarith

theorem actualTailOrder_price (m m' k:ℕ)(h:m'≤m+k):
    (m':ℝ)/(9:ℝ)^k≤(m+1:ℝ)/(3:ℝ)^k:=by
  have hh:(m':ℝ)≤(m+1:ℝ)*(3:ℝ)^k:=by
    exact_mod_cast h.trans (actualOrderGrowth m k)
  have hp:0<(3:ℝ)^k:=by positivity
  rw [show (9:ℝ)^k=((3:ℝ)^k)^2 by rw [←pow_mul,show k*2=2*k by omega,pow_mul];norm_num]
  apply (div_le_div_iff₀ (sq_pos_of_pos hp) hp).2
  simpa [pow_two,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_right hh hp.le

theorem actualPrincipalTailProduct (ratio order:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s N:ℕ)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)
    (hg:∀ j,order j≤order s+(j-s)):
    Real.exp (-4*(order s+1:ℝ)) ≤
      ∏ j ∈ Finset.Ico (s+1) N,
        centeredBox (ratio j) (fun μ=>(historyWidth ratio (j+1) N:ℝ)*
          principalMomentum ratio s N p μ)^order j:=by
  calc
    _≤∏ j ∈ Finset.Ico (s+1) N,Real.exp (-8*(order s+1:ℝ)/(3:ℝ)^(j-s)):=by
      rw [←Real.exp_sum]
      apply Real.exp_le_exp.mpr
      simp_rw [show ∀ j:ℕ, -8*(order s+1:ℝ)/(3:ℝ)^(j-s)=
        (-8*(order s+1:ℝ))*(1/(3:ℝ)^(j-s)) by intro;ring,←Finset.mul_sum]
      have hneg:-8*(order s+1:ℝ)≤0:=by
        have h:(0:ℝ)≤order s:=by positivity
        linarith
      have hl:=mul_le_mul_of_nonpos_left (actualGeomTail_sum s N) hneg
      nlinarith
    _≤_:=by
      apply Finset.prod_le_prod
      · intro j _
        positivity
      · intro j hj
        have hjt:=Finset.mem_Ico.mp hj
        apply le_trans _ (actualPrincipalTailFactor ratio order hr s j N (by omega) hjt.2 p hp)
        apply Real.exp_le_exp.mpr
        have h:=actualTailOrder_price (order s) (order j) (j-s) (hg j)
        rw [show -8*(order s+1:ℝ)/(3:ℝ)^(j-s) = -8*((order s+1:ℝ)/(3:ℝ)^(j-s)) by ring,
          show -8*(order j:ℝ)/(9:ℝ)^(j-s) = -8*((order j:ℝ)/(9:ℝ)^(j-s)) by ring]
        exact mul_le_mul_of_nonpos_left h (by norm_num)

theorem actualPrincipalHistoryFilter_lower (ratio order:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s N:ℕ)(hs:s<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)
    (hg:∀ j,order j≤order s+(j-s)):
    (2/Real.pi)^(4*order s)*Real.exp (-4*(order s+1:ℝ)) ≤
      historyFilter ratio order s N (principalMomentum ratio s N p):=by
  unfold historyFilter
  rw [Finset.prod_eq_prod_Ico_succ_bot hs]
  exact mul_le_mul (actualPrincipalFirstFactor ratio order hr s N hs p hp)
    (actualPrincipalTailProduct ratio order hr s N p hp hg)
    (by positivity) (le_trans (by positivity) (actualPrincipalFirstFactor ratio order hr s N hs p hp))

end
end OriginalActualFlatGraph

namespace OriginalActualFlatGraph
open scoped BigOperators
open Real
noncomputable section

def actualU (q:Momentum):ℝ:=∑ μ:Fin 4,(1-Real.cos (q μ))

theorem actualU_nonneg (q:Momentum):0≤actualU q:=
  Finset.sum_nonneg (fun μ _=>sub_nonneg.mpr (Real.cos_le_one (q μ)))

theorem actualOmega_identity (q:Momentum):
    wilsonOmegaSq q=1+actualU q^2-∑ μ,(1-Real.cos (q μ))^2:=by
  have hs (μ:Fin 4):Real.sin (q μ)^2=
      2*(1-Real.cos (q μ))-(1-Real.cos (q μ))^2:=by
    nlinarith [Real.sin_sq_add_cos_sq (q μ)]
  have hc:(∑ μ:Fin 4,Real.sin (q μ)^2)=2*actualU q-∑ μ,(1-Real.cos (q μ))^2:=by
    unfold actualU
    simp_rw [hs]
    rw [Finset.sum_sub_distrib,Finset.mul_sum]
  change (-1+actualU q)^2+(∑ μ:Fin 4,Real.sin (q μ)^2)=_
  rw [hc]
  ring

theorem actualDenom_nonneg (q:Momentum):
    0≤Real.sqrt (wilsonOmegaSq q)+wilsonK q:=by
  have hs:0≤wilsonOmegaSq q:=by
    unfold wilsonOmegaSq
    positivity
  have h:=Real.le_sqrt_of_sq_le (show (-wilsonK q)^2≤wilsonOmegaSq q by
    unfold wilsonOmegaSq;rw [neg_sq];exact le_add_of_nonneg_right (by positivity))
  linarith

theorem actualDenom_le_qSq (q:Momentum):
    Real.sqrt (wilsonOmegaSq q)+wilsonK q≤vSq q:=by
  have hu:=actualU_nonneg q
  have hs:Real.sqrt (wilsonOmegaSq q)≤1+actualU q:=by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · rw [actualOmega_identity]
      have h:0≤∑ μ:Fin 4,(1-Real.cos (q μ))^2:=by positivity
      nlinarith
  have hb (μ:Fin 4):2*(1-Real.cos (q μ))≤(q μ)^2:=by
    have hh:=Real.abs_sin_le_abs (x:=q μ/2)
    have hsq:=pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,sq_abs] at hsq
    have hf:=Real.cos_two_mul (q μ/2)
    rw [show 2*(q μ/2)=q μ by ring] at hf
    nlinarith [Real.sin_sq_add_cos_sq (q μ/2)]
  have hsum:2*actualU q≤vSq q:=by
    unfold actualU vSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun μ _=>hb μ)
  have hc:wilsonK q = -1+actualU q:=rfl
  linarith

theorem actualSinSum_lower (q:Momentum)(hq:∀ μ,|q μ|≤Real.pi/2):
    (2/Real.pi)^2*vSq q≤∑ μ,Real.sin (q μ)^2:=by
  unfold vSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro μ _
  have hm:=Real.mul_abs_le_abs_sin (hq μ)
  have hs:=pow_le_pow_left₀ (by positivity : 0≤2/Real.pi*|q μ|) hm 2
  rw [mul_pow,sq_abs,sq_abs] at hs
  exact hs

theorem actualBareDenom_pos (q:Momentum)(hq:∀ μ,|q μ|≤Real.pi/2)(hQ:0<vSq q):
    0<Real.sqrt (wilsonOmegaSq q)+wilsonK q:=by
  have hsin:0<∑ μ,Real.sin (q μ)^2:=
    lt_of_lt_of_le (by positivity) (actualSinSum_lower q hq)
  have hs:0≤wilsonOmegaSq q:=by
    unfold wilsonOmegaSq
    positivity
  have hsq:=Real.sq_sqrt hs
  have hd:=actualDenom_nonneg q
  by_contra! hn
  have he:Real.sqrt (wilsonOmegaSq q)=-wilsonK q:=by linarith
  rw [he,neg_sq,wilsonOmegaSq] at hsq
  linarith

theorem actualBareVector_lower (q:Momentum)(hq:∀ μ,|q μ|≤Real.pi/2)(hQ:0<vSq q):
    (2/Real.pi)^2/vSq q≤vSq (bareMomentumVector q):=by
  let d:=Real.sqrt (wilsonOmegaSq q)+wilsonK q
  have hd:0<d:=actualBareDenom_pos q hq hQ
  have hD:d≤vSq q:=actualDenom_le_qSq q
  have hs: d^2≤(vSq q)^2:=pow_le_pow_left₀ hd.le hD 2
  have he:vSq (bareMomentumVector q)=(∑ μ:Fin 4,Real.sin (q μ)^2)/d^2:=by
    unfold vSq bareMomentumVector d
    simp_rw [div_pow]
    rw [Finset.sum_div]
  rw [he]
  calc
    _ = ((2/Real.pi)^2*vSq q)/(vSq q)^2:=by field_simp
    _≤((2/Real.pi)^2*vSq q)/d^2:=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    _≤_:=div_le_div_of_nonneg_right (actualSinSum_lower q hq) (by positivity)

end
end OriginalActualFlatGraph

namespace OriginalActualFlatGraph
open scoped BigOperators
open Real
noncomputable section

def principalFilterFloor (m:ℕ):ℝ:=(2/Real.pi)^(4*m)*Real.exp (-4*(m+1:ℝ))
theorem principalFilterFloor_pos (m:ℕ):0<principalFilterFloor m:=by
  unfold principalFilterFloor
  positivity

theorem actualPrincipalMomentum_sq (ratio:ℕ→ℕ)(s N:ℕ)(p:Momentum):
    vSq (principalMomentum ratio s N p)=vSq p/(historyWidth ratio s N:ℝ)^2:=by
  unfold vSq principalMomentum
  simp_rw [div_pow]
  rw [Finset.sum_div]

theorem actualPrincipalScaledBare_lower (ratio:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s N:ℕ)(hs:s<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)(hQ:0<vSq p):
    1/Real.pi^4 ≤ ((historyWidth ratio s N:ℝ)⁻¹)^2*
      vSq (bareMomentumVector (principalMomentum ratio s N p)):=by
  let M:=historyWidth ratio s N
  have hm:3≤M:=by
    have h:=actualWidth_ge_three_power ratio hr s N
    have hk:1≤N-s:=by omega
    exact le_trans (show 3≤3^(N-s) by
      simpa using pow_le_pow_right' (by decide : (1:ℕ)≤3) hk) h
  have hmR:(3:ℝ)≤M:=by exact_mod_cast hm
  have hM:0<(M:ℝ):=by linarith
  have hq (μ:Fin 4):|principalMomentum ratio s N p μ|≤Real.pi/2:=by
    unfold principalMomentum
    change |p μ/(M:ℝ)|≤_
    rw [abs_div,abs_of_pos hM]
    apply (div_le_iff₀ hM).2
    exact (hp μ).trans (by nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (show (0:ℝ)≤M-2 by linarith)])
  have hqQ:0<vSq (principalMomentum ratio s N p):=by
    rw [actualPrincipalMomentum_sq]
    exact div_pos hQ (by positivity)
  have hb:=actualBareVector_lower (principalMomentum ratio s N p) hq hqQ
  have hread:vSq (principalMomentum ratio s N p)=vSq p/(M:ℝ)^2:=
    actualPrincipalMomentum_sq ratio s N p
  have hbound:vSq p≤4*Real.pi^2:=by
    unfold vSq
    calc
      _≤∑ μ:Fin 4,Real.pi^2:=by
        apply Finset.sum_le_sum
        intro μ _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hp μ) 2
      _=_:=by simp
  calc
    _=(2/Real.pi)^2/(4*Real.pi^2):=by field_simp [Real.pi_pos.ne'];norm_num
    _≤(2/Real.pi)^2/vSq p:=div_le_div_of_nonneg_left (by positivity) hQ hbound
    _=((M:ℝ)⁻¹)^2*((2/Real.pi)^2/vSq (principalMomentum ratio s N p)):=by
      rw [hread]
      field_simp
    _≤_:=mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem actualPrincipalA_floor (ratio order:ℕ→ℕ)(hr:∀ j,3≤ratio j)
    (s N:ℕ)(hs:s<N)(p:Momentum)(hp:∀ μ,|p μ|≤Real.pi)(hQ:0<vSq p)
    (hg:∀ j,order j≤order s+(j-s)):
    (principalFilterFloor (order s))^2/Real.pi^4≤actualHistoryA ratio order s N p:=by
  let M:=historyWidth ratio s N
  have hM:0<M:=historyWidth_pos ratio s N (fun j=>by have:=hr j;omega)
  let l0:Fin 4→Fin M:=fun _=>⟨0,hM⟩
  have hq:aliasMomentum M p l0=principalMomentum ratio s N p:=by
    funext μ
    simp [aliasMomentum,principalMomentum,l0,M]
  let H:=historyFilter ratio order s N (principalMomentum ratio s N p)
  let V:=vSq (bareMomentumVector (principalMomentum ratio s N p))
  have hH:principalFilterFloor (order s)≤H:=
    actualPrincipalHistoryFilter_lower ratio order hr s N hs p hp hg
  have hb:1/Real.pi^4≤((M:ℝ)⁻¹)^2*V:=
    actualPrincipalScaledBare_lower ratio hr s N hs p hp hQ
  have hV:0≤V:=by dsimp [V,vSq]; positivity
  unfold actualHistoryA
  change _≤((M:ℝ)⁻¹)^2*∑ l:Fin 4→Fin M,
    historyFilter ratio order s N (aliasMomentum M p l)^2*
      vSq (bareMomentumVector (aliasMomentum M p l))
  calc
    _=(principalFilterFloor (order s))^2*(1/Real.pi^4):=by ring
    _≤H^2*(((M:ℝ)⁻¹)^2*V):=
      mul_le_mul (pow_le_pow_left₀ (principalFilterFloor_pos _).le hH 2)
        hb (by positivity) (sq_nonneg _)
    _=((M:ℝ)⁻¹)^2*(H^2*V):=by ring
    _≤_ :=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h:=Finset.single_le_sum
        (f:=fun l:Fin 4→Fin M=>historyFilter ratio order s N (aliasMomentum M p l)^2*
          vSq (bareMomentumVector (aliasMomentum M p l)))
        (fun l _=>by unfold vSq;positivity) (Finset.mem_univ l0)
      rw [hq] at h
      exact h

theorem actualStationaryMetric_uniform_floor (ratio order:ℕ→ℕ)(N:ℕ)
    (hr:∀ j,3≤ratio j)(ho:∀ j,Odd (ratio j))(hord:∀ j,0<order j)
    (k:ℕ)(hk:0<k)(hkn:k≤N)(p:Momentum)
    (hp:∀ μ,|p μ|≤Real.pi)(hQ:0<vSq p)
    (hg:∀ j,order j≤order (N-k)+(j-(N-k))):
    let b:ℝ:=(principalFilterFloor (order (N-k)))^2/Real.pi^4
    b/(1+b)≤actualHistoryWeight ratio order N k p:=by
  dsimp only
  let b:ℝ:=(principalFilterFloor (order (N-k)))^2/Real.pi^4
  let A:=actualHistoryA ratio order (N-k) N p
  have hb:0<b:=div_pos (sq_pos_of_pos (principalFilterFloor_pos _)) (by positivity)
  have hA:b≤A:=actualPrincipalA_floor ratio order hr (N-k) N (by omega) p hp hQ hg
  have hpos:0<A:=lt_of_lt_of_le hb hA
  calc
    _=b/(1+b):=rfl
    _≤A/(1+A):=(div_le_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith)
    _≤_:=actualHistoryWeight_generated_lower ratio order N
      (fun j=>by have:=hr j;omega) ho hord k hkn p

end
end OriginalActualFlatGraph
#print axioms OriginalActualFlatGraph.principalFilterFloor_pos
#print axioms OriginalActualFlatGraph.actualPrincipalMomentum_sq
#print axioms OriginalActualFlatGraph.actualPrincipalScaledBare_lower
#print axioms OriginalActualFlatGraph.actualPrincipalA_floor
#print axioms OriginalActualFlatGraph.actualStationaryMetric_uniform_floor
