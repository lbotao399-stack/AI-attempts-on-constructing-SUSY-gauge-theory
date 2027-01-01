import Step05ActualOriginalPhysicalPriorExpSeries432
import Step05ActualOriginalWeightedMonomialFubini432

/-! Weighted complete numbered original curvature monomial sum:
absolute all-lift coefficient summability pays physical series
interchange and semantic normalized Taylor derivatives. The only
bank price hypothesis is the actual inherited universal weighted
absolute coefficient bound at the same labelled cover. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Step17Source.Occupied.Marked
open scoped BigOperators NNReal ENNReal
variable {Q Z:Type} [Fintype Q]

theorem rawTopWeightedMonomialAbsolute432
    (f:Q→Z→ℝ→ℝ)(c:Q→Z→ℕ→ℝ)(b:Q→Z→ℝ)(l:Z→ℕ)(C B u w:ℝ)
    (hC:0≤C)(hB:0≤B)(hu:2* |w| *B≤u)
    (hc:∀q,Summable (fun z=>|b q z| *Real.exp (u*l z)))
    (hS:∀q z,RawTopExpSeries432 (f q z) (c q z) C ((2*(l z:ℝ)+4)*B)):
    Summable (fun zk:(Q×Z)×ℕ=>‖b zk.1.1 zk.1.2*w^zk.2*c zk.1.1 zk.1.2 zk.2‖):=by
  let I:=Q×Z
  let g:=fun z:I=>b z.1 z.2
  have hg:Summable (fun z:I=>|g z| *Real.exp (u*l z.2)):=by
    apply (summable_prod_of_nonneg (fun z:I=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).mpr
    exact ⟨hc,(hasSum_fintype _).summable⟩
  have hmajor:=rawTopLiftedExpMajorant432 g (fun z:I=>l z.2) C B |w| u hC hB (abs_nonneg _) hu hg
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hmajor
  intro zk
  rcases zk with ⟨⟨q,z⟩,k⟩
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,g]
  have hp:|c q z k|≤C*(((2*(l z:ℝ)+4)*B)^k/(k.factorial:ℝ)):=by
    simpa only [Real.norm_eq_abs] using (hS q z).price k
  calc
    _≤|b q z| *|w|^k*(C*(((2*(l z:ℝ)+4)*B)^k/(k.factorial:ℝ))):=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _=_:=by rw [mul_pow |w| ((2*(l z:ℝ)+4)*B)];ring

theorem rawTopWeightedMonomialSeries432
    (f:Q→Z→ℝ→ℝ)(c:Q→Z→ℕ→ℝ)(b:Q→Z→ℝ)(l:Z→ℕ)(C B u w:ℝ)
    (hC:0≤C)(hB:0≤B)(hu:2* |w| *B≤u)
    (hc:∀q,Summable (fun z=>|b q z| *Real.exp (u*l z)))
    (hS:∀q z,RawTopExpSeries432 (f q z) (c q z) C ((2*(l z:ℝ)+4)*B)):
    rawTopWeightedMonomialValue432 f b w=∑'k:ℕ,w^k*rawTopWeightedMonomialCoefficient432 c b k:=by
  have ha:=rawTopWeightedMonomialAbsolute432 f c b l C B u w hC hB hu hc hS
  exact rawTopWeightedMonomialFubini432 f c b w ha (fun p=>(hS p.1 p.2).series w)

theorem rawTopWeightedMonomialTaylor432
    (f:Q→Z→ℝ→ℝ)(c:Q→Z→ℕ→ℝ)(b:Q→Z→ℝ)(l:Z→ℕ)(C B u:ℝ)(r:NNReal)
    (hC:0≤C)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hc:∀q,Summable (fun z=>|b q z| *Real.exp (u*l z)))
    (hS:∀q z,RawTopExpSeries432 (f q z) (c q z) C ((2*(l z:ℝ)+4)*B))(k:ℕ):
    rawTopNormalizedTaylor432 (rawTopWeightedMonomialValue432 f b) k=
      rawTopWeightedMonomialCoefficient432 c b k:=by
  rw [rawTopNormalizedTaylorEq432]
  apply rawTopOriginalPhysicalScalarDerivative432 _ _ r hr
  · have ha:=rawTopWeightedMonomialAbsolute432 f c b l C B u (r:ℝ) hC hB
      (by simpa [abs_of_nonneg r.coe_nonneg] using hu) hc hS
    exact rawTopOriginalFinitePlaneCoefficientMass432 b c r r.coe_nonneg ha
  · intro w hw
    have hwr:|w|≤(r:ℝ):=by rw [mem_eball_zero_iff] at hw;exact le_of_lt (by exact_mod_cast hw)
    exact rawTopWeightedMonomialSeries432 f c b l C B u w hC hB
       ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr (by norm_num)) hB).trans hu) hc hS

theorem rawTopWeightedMonomialAnalytic432
    (f:Q→Z→ℝ→ℝ)(c:Q→Z→ℕ→ℝ)(b:Q→Z→ℝ)(l:Z→ℕ)(C B u:ℝ)(r:NNReal)
    (hC:0≤C)(hB:0≤B)(hr:0<r)(hu:2*(r:ℝ)*B≤u)
    (hc:∀q,Summable (fun z=>|b q z| *Real.exp (u*l z)))
    (hS:∀q z,RawTopExpSeries432 (f q z) (c q z) C ((2*(l z:ℝ)+4)*B)):
    AnalyticAt ℝ (rawTopWeightedMonomialValue432 f b) 0:=by
  apply rawTopOriginalPhysicalScalarAnalytic432 _ (rawTopWeightedMonomialCoefficient432 c b) r hr
  · have ha:=rawTopWeightedMonomialAbsolute432 f c b l C B u (r:ℝ) hC hB
      (by simpa [abs_of_nonneg r.coe_nonneg] using hu) hc hS
    exact rawTopOriginalFinitePlaneCoefficientMass432 b c r r.coe_nonneg ha
  · intro w hw
    have hwr:|w|≤(r:ℝ):=by rw [mem_eball_zero_iff] at hw;exact le_of_lt (by exact_mod_cast hw)
    exact rawTopWeightedMonomialSeries432 f c b l C B u w hC hB
       ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr (by norm_num)) hB).trans hu) hc hS

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopWeightedMonomialAbsolute432
#print axioms Step17Source.Occupied.Marked.rawTopWeightedMonomialSeries432
#print axioms Step17Source.Occupied.Marked.rawTopWeightedMonomialTaylor432

#print axioms Step17Source.Occupied.Marked.rawTopWeightedMonomialAnalytic432
