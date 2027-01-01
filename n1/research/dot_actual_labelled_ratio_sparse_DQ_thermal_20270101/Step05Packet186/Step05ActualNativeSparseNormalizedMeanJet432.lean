import Step05ActualNativeNormalizedMeanCompactOrder432
import Step05ActualNativeLocalBothCompositionPrice432

/-! Exact physical compact normalizer acting on any genuine local
sparse original connector mean. Positive true radius shell m>0 and
k0 unit-ball bound, all positive/zero jets D^k; compact outer normalizer
constant chosen before external dimension/physical period/L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped ContDiff Topology Matrix.Norms.L2Operator

theorem rawTopNativeSparseNormalizedMeanJet432(K:ℕ)(m:ℝ)(hm:0<m):
    ∃C:ℝ,1≤C∧∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],∀(Q:E→Mat2)(p:E)(D:ℝ),1≤D→
      ContDiffAt ℝ K Q p→(∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j Q p‖≤D^j)→m≤rawTopNativeActualMeanRadiusSq432 (Q p)→
      ContDiffAt ℝ K (actualFirstProtectedNormalizedMean432∘Q) p∧
      ∀k:ℕ,1≤k→k≤K→‖iteratedFDeriv ℝ k (actualFirstProtectedNormalizedMean432∘Q) p‖≤(C*D)^k:=by
  obtain ⟨A,hA,houter⟩:=rawTopNativeActualNormalizedMeanCompactOrder432 K m hm
  let C:ℝ:=(K.factorial:ℝ)*A
  have hF:1≤(K.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos K
  have hC:1≤C:=one_le_mul_of_one_le_of_one_le hF hA
  refine ⟨C,hC,?_⟩
  intro E _ _ Q p D hD hQ hJet hRad
  have hQ0:‖Q p‖≤1:=by simpa [norm_iteratedFDeriv_zero] using hJet 0 (Nat.zero_le K)
  have h:=houter (Q p) hQ0 hRad
  refine ⟨(h.1.of_le (by simp)).comp p hQ,?_⟩
  intro k hk hkK
  have hb:=rawTopNativeLocalBothCompositionPrice432 Q actualFirstProtectedNormalizedMean432 p k
    (hQ.of_le (by exact_mod_cast hkK)) (h.1.of_le (by simp)) A D (fun j hj=>h.2 j (hj.trans hkK))
    (fun j _ hj=>hJet j (hj.trans hkK))
  have hkf:(k.factorial:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_le hkK
  have hDp:0≤D^k:=pow_nonneg (by linarith) _
  calc
    _≤k.factorial*A*D^k:=hb
    _≤C*D^k:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkf (by linarith)) hDp
    _≤C^k*D^k:=mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hC hk) hDp
    _=(C*D)^k:=(mul_pow C D k).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSparseNormalizedMeanJet432
