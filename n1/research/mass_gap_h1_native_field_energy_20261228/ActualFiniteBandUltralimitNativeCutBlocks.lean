import XuGap.ActualFiniteBandUltralimitCutCoherence
import XuGap.ActualCLMCauchy

/-! Actual rescaled source blocks and uniform tail survive the
finite-band ultralimit before the unbounded field is assembled. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

structure NativeCutBlocks where
  data : ℕ → ℕ → ℕ → H →L[ℂ] H
  size : ∀ l m, ∃ C : ℝ, ∀ i, ‖data l m i‖ ≤ C
  left : ∀ (l m i : ℕ), S.cut (e i*l) * data l m i = data l m i
  left_nest : ∀ {l n : ℕ}, l ≤ n → ∀ m i, S.cut (e i*l) * data n m i = data l m i
  right : ∀ (l : ℕ) {m k : ℕ}, m ≤ k → ∀ i, data l k i * S.cut (e i*m) = data l m i
  tail : ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
    ∀ i, ‖data n m i-data k m i‖ ≤ ε

variable (B : NativeCutBlocks S e)

def nativeBlockBound (l m : ℕ) : ℝ := Classical.choose (B.size l m)

theorem nativeBlock_bound (l m i : ℕ) : ‖B.data l m i‖ ≤ nativeBlockBound S e B l m :=
  Classical.choose_spec (B.size l m) i

theorem nativeBlock_band (l m : ℕ) (L : ℝ) (_hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i v, S.cut (e i*L) v = v →
      S.cut (e i*M) (B.data l m i v) = B.data l m i v :=
  ⟨l,Nat.cast_nonneg l,fun i v _ => DFunLike.congr_fun (B.left l m i) v⟩

def nativeLimitBlock (l m : ℕ) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  mapHilbert U S e he (B.data l m) (nativeBlockBound S e B l m) (nativeBlock_bound S e B l m)
    (nativeBlock_band S e B l m)

theorem nativeLimitBlock_right (l : ℕ) {m k : ℕ} (h : m ≤ k) :
    nativeLimitBlock U S e he B l k * scaledCut U S e he m (Nat.cast_nonneg m) =
      nativeLimitBlock U S e he B l m := by
  apply hilbert_ext_embed
  intro u
  unfold nativeLimitBlock scaledCut
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (B.right l h i) (u.seq.val i)


theorem nativeLimitBlock_left {l n : ℕ} (h : l ≤ n) (m : ℕ) :
    scaledCut U S e he l (Nat.cast_nonneg l) * nativeLimitBlock U S e he B n m =
      nativeLimitBlock U S e he B l m := by
  apply hilbert_ext_embed
  intro u
  unfold nativeLimitBlock scaledCut
  simp only [ContinuousLinearMap.mul_apply,mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun (B.left_nest h m i) (u.seq.val i)

theorem nativeLimitBlock_cost (l m : ℕ) (K : ℝ) (hK : ∀ i, ‖B.data l m i‖ ≤ K) :
    ‖nativeLimitBlock U S e he B l m‖ ≤ K := by
  let F := mapHilbert U S e he (B.data l m) K hK (nativeBlock_band S e B l m)
  have hEq : nativeLimitBlock U S e he B l m = F := by
    apply hilbert_ext_embed
    intro u
    unfold nativeLimitBlock F
    simp only [mapHilbert_embed]
    congr 1
  rw [hEq]
  exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (B.data l m 0)).trans (hK 0))
    (mapHilbert_bound U S e he (B.data l m) K hK (nativeBlock_band S e B l m))

theorem nativeLimitBlock_diff_bound (m n k : ℕ) (ε : ℝ)
    (hε : ∀ i, ‖B.data n m i-B.data k m i‖ ≤ ε) :
    ‖nativeLimitBlock U S e he B n m-nativeLimitBlock U S e he B k m‖ ≤ ε := by
  let A i := B.data n m i-B.data k m i
  have hA (L : ℝ) (_ : 0 ≤ L) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ i v, S.cut (e i*L) v = v → S.cut (e i*M) (A i v) = A i v := by
    refine ⟨((max n k:ℕ):ℝ), Nat.cast_nonneg _, fun i v _ => ?_⟩
    have hn : e i*(n:ℝ) ≤ e i*((max n k:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left n k) (he i)
    have hk : e i*(k:ℝ) ≤ e i*((max n k:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right n k) (he i)
    have hn' : S.cut (e i*((max n k:ℕ):ℝ))*B.data n m i = B.data n m i := by
      rw [← B.left n m i,← mul_assoc,S.nested_reverse_actual hn,B.left n m i]
    have hk' : S.cut (e i*((max n k:ℕ):ℝ))*B.data k m i = B.data k m i := by
      rw [← B.left k m i,← mul_assoc,S.nested_reverse_actual hk,B.left k m i]
    unfold A
    rw [ContinuousLinearMap.sub_apply,map_sub]
    exact congrArg₂ (·-·) (DFunLike.congr_fun hn' v) (DFunLike.congr_fun hk' v)
  let F := mapHilbert U S e he A ε hε hA
  have hEq : nativeLimitBlock U S e he B n m-nativeLimitBlock U S e he B k m = F := by
    apply hilbert_ext_embed
    intro u
    unfold nativeLimitBlock F
    simp only [ContinuousLinearMap.sub_apply,mapHilbert_embed,← map_sub]
    congr 1
  rw [hEq]
  exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (A 0)).trans (hε 0))
    (mapHilbert_bound U S e he A ε hε hA)

theorem nativeLimitBlock_cauchy (m : ℕ) :
    CauchySeq (fun n => nativeLimitBlock U S e he B n m) := by
  apply actualCLMCauchy
  intro ε hε
  obtain ⟨N,hN⟩ := B.tail m (ε/2) (by positivity)
  refine ⟨N,fun n k hn hk => ?_⟩
  exact (nativeLimitBlock_diff_bound U S e he B m n k (ε/2) (hN n k hn hk)).trans_lt (by linarith)


end ActualUltraPreHilbert

#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_left
#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_cost
#print axioms XuGap.ActualUltraPreHilbert.nativeBlock_bound
#print axioms XuGap.ActualUltraPreHilbert.nativeBlock_band
#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_right
#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_diff_bound
#print axioms XuGap.ActualUltraPreHilbert.nativeLimitBlock_cauchy
end XuGap
