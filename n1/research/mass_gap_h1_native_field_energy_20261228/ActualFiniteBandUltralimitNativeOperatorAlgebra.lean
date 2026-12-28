import XuGap.ActualFiniteBandUltralimitCutCoherence

/-! Native bounded componentwise maps preserve products, differences and
uniform product errors under the actual Hilbert finite-band ultralimit. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
structure NativeBoundedMap where
  data : ℕ → H →L[ℂ] H
  cost : ℝ
  normBound : ∀ i, ‖data i‖ ≤ cost
  band : ∀ L : ℝ, 0 ≤ L → ∃ M : ℝ, 0 ≤ M ∧
    ∀ i v, S.cut (e i*L) v = v → S.cut (e i*M) (data i v) = data i v

def NativeBoundedMap.limit (A : NativeBoundedMap S e) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  mapHilbert U S e he A.data A.cost A.normBound A.band

theorem NativeBoundedMap.limit_cost (A : NativeBoundedMap S e) :
    ‖A.limit U S e he‖ ≤ A.cost :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (A.data 0)).trans (A.normBound 0))
    (mapHilbert_bound U S e he A.data A.cost A.normBound A.band)

theorem NativeBoundedMap.product_exact (A B C : NativeBoundedMap S e)
    (h : ∀ i, A.data i*B.data i = C.data i) :
    A.limit U S e he * B.limit U S e he = C.limit U S e he := by
  apply hilbert_ext_embed
  intro u
  unfold NativeBoundedMap.limit
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (h i) (u.seq.val i)

theorem NativeBoundedMap.diff_exact (A B C : NativeBoundedMap S e)
    (h : ∀ i, A.data i-B.data i = C.data i) :
    A.limit U S e he - B.limit U S e he = C.limit U S e he := by
  apply hilbert_ext_embed
  intro u
  unfold NativeBoundedMap.limit
  simp only [ContinuousLinearMap.sub_apply,mapHilbert_embed,← map_sub]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (h i) (u.seq.val i)

include he in
def NativeBoundedMap.diff (A B : NativeBoundedMap S e) (K : ℝ)
    (hK : ∀ i, ‖A.data i-B.data i‖ ≤ K) : NativeBoundedMap S e where
  data i := A.data i-B.data i
  cost := K
  normBound := hK
  band L hL := by
    obtain ⟨M,hM,hA⟩ := A.band L hL
    obtain ⟨N,hN,hB⟩ := B.band L hL
    refine ⟨max M N,hM.trans (le_max_left M N),fun i v hv => ?_⟩
    have hM' := mul_le_mul_of_nonneg_left (le_max_left M N) (he i)
    have hN' := mul_le_mul_of_nonneg_left (le_max_right M N) (he i)
    have hA' : S.cut (e i*max M N) (A.data i v) = A.data i v := by
      rw [← hA i v hv,← ContinuousLinearMap.mul_apply,S.nested_reverse_actual hM',hA i v hv]
    have hB' : S.cut (e i*max M N) (B.data i v) = B.data i v := by
      rw [← hB i v hv,← ContinuousLinearMap.mul_apply,S.nested_reverse_actual hN',hB i v hv]
    rw [ContinuousLinearMap.sub_apply,map_sub,hA',hB']

def NativeBoundedMap.product (A B : NativeBoundedMap S e) : NativeBoundedMap S e where
  data i := A.data i*B.data i
  cost := A.cost*B.cost
  normBound i := (norm_mul_le _ _).trans (mul_le_mul (A.normBound i) (B.normBound i)
    (norm_nonneg _) ((norm_nonneg (A.data i)).trans (A.normBound i)))
  band L hL := by
    obtain ⟨M,hM,hb⟩ := B.band L hL
    obtain ⟨N,hN,ha⟩ := A.band M hM
    refine ⟨N,hN,fun i v hv => ?_⟩
    rw [ContinuousLinearMap.mul_apply]
    exact ha i (B.data i v) (hb i v hv)

theorem NativeBoundedMap.product_diff_bound (A B C : NativeBoundedMap S e) (K : ℝ)
    (hK : ∀ i, ‖A.data i*B.data i-C.data i‖ ≤ K) :
    ‖A.limit U S e he * B.limit U S e he - C.limit U S e he‖ ≤ K := by
  let P := NativeBoundedMap.product S e A B
  let D := NativeBoundedMap.diff S e he P C K hK
  have hp := NativeBoundedMap.product_exact U S e he A B P (fun _ => rfl)
  have hd := NativeBoundedMap.diff_exact U S e he P C D (fun _ => rfl)
  rw [hp,hd]
  exact NativeBoundedMap.limit_cost U S e he D



end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.NativeBoundedMap.limit_cost
#print axioms XuGap.ActualUltraPreHilbert.NativeBoundedMap.product_exact
#print axioms XuGap.ActualUltraPreHilbert.NativeBoundedMap.diff_exact
#print axioms XuGap.ActualUltraPreHilbert.NativeBoundedMap.product_diff_bound
end XuGap
