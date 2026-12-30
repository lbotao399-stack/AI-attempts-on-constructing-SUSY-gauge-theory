import OriginalActualPrincipalPathPower851
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Literal finite selected matrix resolvent. Same spectral/path
entry estimates split at an arbitrary integer n0; the path and
geometric tail prices apply to the SAME signed inverse series. -/
namespace XuGap.ActualSelectedResolventSplit851
open Matrix
open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]

theorem actualSplitSeries (a:ℕ→ℝ)(q B D:ℝ)(hq:0≤q)(hql:q<1)(hB:1≤B)(hD:0≤D)
    (h0:∀ n,0≤a n)(hq' :∀ n,a n≤q^n)(hB':∀ n,a n≤B^n*D)(n0:ℕ):
    ∑' n:ℕ,a n≤(n0:ℝ)*B^n0*D+q^n0/(1-q):=by
  have hqs:Summable (fun n:ℕ=>q^n):=summable_geometric_of_lt_one hq hql
  have ha:Summable a:=hqs.of_nonneg_of_le h0 hq'
  have hs:Summable (fun n:ℕ=>a (n+n0)):= (summable_nat_add_iff n0).mpr ha
  have hqt:Summable (fun n:ℕ=>q^(n+n0)):= (summable_nat_add_iff n0).mpr hqs
  rw [←ha.sum_add_tsum_nat_add n0]
  have hpre:(∑ n∈Finset.range n0,a n)≤(n0:ℝ)*B^n0*D:=by
    calc
      _≤∑ n∈Finset.range n0,B^n0*D:=by
        apply Finset.sum_le_sum
        intro n hn
        exact (hB' n).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hB (Nat.le_of_lt (Finset.mem_range.mp hn))) hD)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]; ring
  have hpost:(∑' n:ℕ,a (n+n0))≤q^n0/(1-q):=by
    calc
      _≤(∑' n:ℕ,q^(n+n0)):=hs.tsum_le_tsum (fun n=>hq' _) hqt
      _=_:=by simp_rw [pow_add]; rw [tsum_mul_right,tsum_geometric_of_lt_one hq hql]; ring
  linarith

theorem actualResolventSeries (A:Matrix I I ℝ)(m M u:ℝ)(hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(A-m•(1:Matrix I I ℝ)).PosSemidef)
    (hU:(M•(1:Matrix I I ℝ)-A).PosSemidef):
    (A+u•(1:Matrix I I ℝ))⁻¹=(M+u)⁻¹•(∑' n:ℕ,actualResolventDefect A M u ^ n):=by
  let T:=actualResolventDefect A M u
  have hMp:0<M:=hm.trans hM
  have hc:0<M+u:=by linarith
  have hq:(M-m)/M<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hs:=actualResolventPowerContraction A m M u hm hM hu hL hU 1
  have hT:‖T‖<1:=by
    dsimp [T]
    rw [pow_one,pow_one] at hs
    exact hs.trans_lt hq
  have hEq:(M+u)⁻¹•(A+u•(1:Matrix I I ℝ))=1-T:=by
    ext i j
    change (M+u)⁻¹*(A i j+u*(1:Matrix I I ℝ) i j) = (1:Matrix I I ℝ) i j-(M+u)⁻¹*(M*(1:Matrix I I ℝ) i j-A i j)
    field_simp [hc.ne']
    ring
  apply Matrix.inv_eq_right_inv
  rw [mul_smul_comm,←smul_mul_assoc,hEq]
  exact mul_neg_geom_series T hT

theorem actualResolventCutoffEntry (A:Matrix I I ℝ)(m M u:ℝ)(hm:0<m)(hM:m<M)(hu:0≤u)
    (hL:(A-m•(1:Matrix I I ℝ)).PosSemidef)(hU:(M•(1:Matrix I I ℝ)-A).PosSemidef)
    (d:I→I→ℝ)(ρ B:ℝ)(hρ:0≤ρ)(hB:1≤B)
    (hzero:∀ i,d i i=0)(htri:∀ i j k,d i j≤d i k+d k j)
    (hrow:∀ i,∑ j:I,weightAbs d ρ (actualResolventDefect A M u) i j≤B)
    (n0:ℕ)(i j:I):
    |((A+u•(1:Matrix I I ℝ))⁻¹) i j|≤(M+u)⁻¹*
      ((n0:ℝ)*B^n0*Real.exp (-ρ*d i j)+((M-m)/M)^n0/(1-(M-m)/M)):=by
  let T:=actualResolventDefect A M u
  let q:=(M-m)/M
  have hMp:0<M:=hm.trans hM
  have hc:0<M+u:=by linarith
  have hq:0≤q:=div_nonneg (by linarith) hMp.le
  have hql:q<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hspec:∀ n:ℕ,‖T^n‖≤q^n:=actualResolventPowerContraction A m M u hm hM hu hL hU
  have hT:‖T‖<1:=by
    have h:=hspec 1
    rw [pow_one,pow_one] at h
    exact h.trans_lt hql
  have hSum:Summable (fun n:ℕ=>T^n):=summable_geometric_of_norm_lt_one hT
  have hAct:∀ n:ℕ,|(T^n) i j|≤q^n:=fun n=>(actualOpEntry (T^n) i j).trans (hspec n)
  have habs:Summable (fun n:ℕ=>|(T^n) i j|):=(summable_geometric_of_lt_one hq hql).of_nonneg_of_le (fun _=>abs_nonneg _) hAct
  have hsplit:=actualSplitSeries (fun n=>|(T^n) i j|) q B (Real.exp (-ρ*d i j)) hq hql hB
    (Real.exp_nonneg _) (fun _=>abs_nonneg _) hAct
    (fun n=>actualEntryWeightedPower d ρ B hρ (by linarith) hzero htri T hrow n i j) n0
  rw [actualResolventSeries A m M u hm hM hu hL hU]
  change |(M+u)⁻¹*((∑' n:ℕ,T^n) i j)|≤_
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hc.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
  have he:(∑' n:ℕ,T^n) i j=∑' n:ℕ,(T^n) i j:=by
    let e : Matrix I I ℝ →ₗ[ℝ] ℝ := {toFun:=fun X=>X i j, map_add':=fun _ _=>rfl, map_smul':=fun _ _=>rfl}
    let f:=e.mkContinuous 1 (fun X=>by
      change ‖X i j‖≤1*‖X‖
      simpa only [one_mul,Real.norm_eq_abs] using actualOpEntry X i j)
    exact f.map_tsum hSum
  rw [he]
  have habs':Summable (fun n:ℕ=>‖(T^n) i j‖):=by simpa only [Real.norm_eq_abs] using habs
  have htriSum:|(∑' n:ℕ,(T^n) i j)|≤∑' n:ℕ,|(T^n) i j|:=by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs'
  exact htriSum.trans hsplit

end
end XuGap.ActualSelectedResolventSplit851
#print axioms XuGap.ActualSelectedResolventSplit851.actualSplitSeries
#print axioms XuGap.ActualSelectedResolventSplit851.actualResolventSeries
#print axioms XuGap.ActualSelectedResolventSplit851.actualResolventCutoffEntry
