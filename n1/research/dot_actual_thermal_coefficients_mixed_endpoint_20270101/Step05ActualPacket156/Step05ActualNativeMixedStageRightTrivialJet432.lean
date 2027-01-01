import Step05ActualNativeMixedStageFirstDerivativeJet432
import Step05ActualNativeLocalProductDerivativeOrder432

/-! True direct right-trivialized DQ model from the independent
marked fine derivative of a two-stage physical matrix chart. All
external mixed derivatives through K cost D (2D)^k from actual F
jets through K+1 and the exact matrix adjoint. This is a derivative
receiver, not the original Borel selector population. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {E B:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup B][NormedSpace ℝ B]

def rawTopNativeMixedStageRightTrivial432(f:E×B→Mat2)(b:B)(a:E):Mat2:=
  rawTopNativeMixedStageFirstDerivative432 f b a * star (f (a,0))

theorem rawTopNativeMixedStageRightTrivialJet432(f:E×B→Mat2)(b:B)(hb:‖b‖≤1)(K:ℕ)
    (hf:ContDiffAt ℝ (K+1:ℕ∞ω) f 0)(D:ℝ)(hD:1≤D)
    (hJet:∀j:ℕ,j≤K+1→‖iteratedFDeriv ℝ j f 0‖≤D^j):
    ContDiffAt ℝ K (rawTopNativeMixedStageRightTrivial432 f b) 0∧
    ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeMixedStageRightTrivial432 f b) 0‖≤D*(2*D)^k:=by
  let G:=rawTopNativeMixedStageFirstDerivative432 f b
  let H:=fun a:E=>star (f (a,0))
  have hG:=rawTopNativeMixedStageFirstDerivativeJet432 f b hb K hf D hD (fun j _ hj=>hJet j hj)
  let P:=rawTopNativeMixedStageExternalCLM432 (E:=E) (B:=B)
  have hP:‖P‖≤1:=rawTopNativeMixedStageExternalNorm432
  have hfK:ContDiffAt ℝ K f 0:=hf.of_le (by simp)
  have hF:ContDiffAt ℝ K (f∘P) 0:=by
    have hh:=hfK
    rw [←map_zero P] at hh
    exact hh.comp _ P.contDiff.contDiffAt
  have hHeq:H=rawTopNativeMat2StarCLM432∘f∘P:=rfl
  have hHs:ContDiffAt ℝ K H 0:=by rw [hHeq];exact rawTopNativeMat2StarCLM432.contDiff.contDiffAt.comp _ hF
  have hH(k:ℕ)(hk:k≤K):‖iteratedFDeriv ℝ k H 0‖≤D^k:=by
    rw [hHeq]
    refine (rawTopNativeMat2StarCLM432.norm_iteratedFDeriv_comp_left hF (x:=0) (n:=k) (by exact_mod_cast hk)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) rawTopNativeMat2StarNorm432).trans
      ((rawTopNativeLocalLinearJetNorm432 P hP f k (hfK.of_le (by exact_mod_cast hk))).trans (hJet k (by omega)))
  refine ⟨hG.1.mul hHs,?_⟩
  intro k hk
  have hGu:ContDiffWithinAt ℝ K G Set.univ 0:=hG.1.contDiffWithinAt
  have hHu:ContDiffWithinAt ℝ K H Set.univ 0:=hHs.contDiffWithinAt
  obtain ⟨u,hu,h0u,hU⟩:=hGu.contDiffOn' (m:=(K:ℕ∞ω)) le_rfl (by simp)
  obtain ⟨v,hv,h0v,hV⟩:=hHu.contDiffOn' (m:=(K:ℕ∞ω)) le_rfl (by simp)
  have hU':ContDiffOn ℝ K G u:=by simpa using hU
  have hV':ContDiffOn ℝ K H v:=by simpa using hV
  have ho:IsOpen (u∩v):=hu.inter hv
  have hx:(0:E)∈u∩v:=⟨h0u,h0v⟩
  have hh:=norm_iteratedFDerivWithin_mul_le (hU'.mono Set.inter_subset_left) (hV'.mono Set.inter_subset_right)
    ho.uniqueDiffOn hx (show (k:ℕ∞ω)≤K by exact_mod_cast hk)
  simp_rw [iteratedFDerivWithin_of_isOpen _ ho hx] at hh
  change ‖iteratedFDeriv ℝ k (fun a=>G a*H a) 0‖≤_
  refine hh.trans ?_
  calc
    _≤∑i∈Finset.range (k+1),(k.choose i:ℝ)*D^(i+1)*D^(k-i):=by
      apply Finset.sum_le_sum
      intro i hi
      have hil:i≤k:=by simpa using hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hG.2 i (hil.trans hk)) (by positivity))
        (hH (k-i) (by omega)) (norm_nonneg _) (by positivity)
    _=D*(∑i∈Finset.range (k+1),(k.choose i:ℝ)*D^i*D^(k-i)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by rw [pow_succ D i];ring)
    _=D*(D+D)^k:=by rw [show (∑i∈Finset.range (k+1),(k.choose i:ℝ)*D^i*D^(k-i))=(D+D)^k from
      by simpa [mul_comm,mul_assoc,mul_left_comm] using (add_pow D D k).symm]
    _=D*(2*D)^k:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeMixedStageRightTrivialJet432
