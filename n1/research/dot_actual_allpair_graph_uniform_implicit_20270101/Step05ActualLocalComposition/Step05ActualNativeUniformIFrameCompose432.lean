import Step05ActualNativeUniformIImplicitGraph432
import Step05ActualNativeLocalBothCompositionPrice432

/-! Apply genuine cardinal-uniform implicit graph bound to any local
actual based physical bank with an explicit positive-jet price.
Only projection of the same actual chosen branch; no roster sum.
The physical bank is supplied by literal retained copied/one-hot word.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter

theorem rawTopNativeUniformIFrameCompose432(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
    ∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],∀(f:E→ActualOldBasedMatrixBank432 I)(x:E)
    (ψ:ActualOldBasedMatrixBank432 I→FrameVec I),
    ‖f x-actualOldBasedFlatBank432 (I:=I)‖<r→‖ψ (f x)‖<r→
    ContDiffAt ℝ K f x→ContDiffAt ℝ K ψ (f x)→
    (∀ᶠ A in 𝓝 (f x),actualOldBasedFrameY432 A (ψ A)=0)→
    ∀D:ℝ,1≤D→(∀j:ℕ,1≤j→j≤K→‖iteratedFDeriv ℝ j f x‖≤D^j)→
    ContDiffAt ℝ K (ψ∘f) x∧∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j (ψ∘f) x‖≤(C*D)^j:=by
  obtain ⟨r0,B,hr0,hB,hGraph⟩:=rawTopNativeActualUniformIImplicitGraph432 K
  let r:=min r0 1
  let C:ℝ:=(K.factorial:ℝ)*B
  have hK:1≤(K.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos K
  have hC:1≤C:=one_le_mul_of_one_le_of_one_le hK hB
  refine ⟨r,C,lt_min hr0 zero_lt_one,hC,?_⟩
  intro I _ _ _ E _ _ f x ψ hAx hz hf hψ he D hD hJ
  let W:=fun a:ActualOldBasedMatrixBank432 I=>(a,ψ a)
  let R:=ContinuousLinearMap.snd ℝ (ActualOldBasedMatrixBank432 I) (FrameVec I)
  have hW:ContDiffAt ℝ K W (f x):=contDiff_id.contDiffAt.prodMk hψ
  have hR:ψ=R∘W:=rfl
  have hRnorm:‖R‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    exact (le_max_right _ _).trans_eq (one_mul _).symm
  have hψcap:∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j ψ (f x)‖≤B:=by
    intro j hj
    by_cases h0:j=0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      exact ((hz.le.trans (min_le_right _ _))).trans hB
    rw [hR]
    refine (R.norm_iteratedFDeriv_comp_left hW (x:=f x) (n:=j) (by exact_mod_cast hj)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hRnorm).trans
      (hGraph I (f x) ψ (hAx.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _)) hψ he j (by omega) hj)
  refine ⟨hψ.comp x hf,?_⟩
  intro j hj
  by_cases h0:j=0
  · subst j
    rw [norm_iteratedFDeriv_zero,pow_zero]
    exact hz.le.trans (min_le_right _ _)
  have h:=rawTopNativeLocalBothCompositionPrice432 f ψ x j (hf.of_le (by exact_mod_cast hj))
    (hψ.of_le (by exact_mod_cast hj)) B D (fun t ht=>hψcap t (ht.trans hj)) (fun t ht htk=>hJ t ht (htk.trans hj))
  have hjf:(j.factorial:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_le hj
  calc
    _≤(j.factorial:ℝ)*B*D^j:=h
    _≤C*D^j:=by unfold C;gcongr
    _≤C^j*D^j:=mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hC (show 1≤j by omega)) (by positivity)
    _=(C*D)^j:=(mul_pow C D j).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeUniformIFrameCompose432
