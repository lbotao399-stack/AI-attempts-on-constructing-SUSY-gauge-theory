import Step05ActualNativeUniformIGradientRead432
import Step05ActualNativeFixedOuterCompactOrder432
import Step05ActualNativeLocalLinearJetNormAt432
import ActualOldNativeRawUniformHessian432

/-! Fixed two-endpoint pair gradient role has a compact derivative
bound at every finite K on one fixed finite pair neighborhood. The
same full physical bank/frame restricts to each pair by a norm≤1
linear map. No factor proportional to the number of frame sites. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
open Filter Topology

theorem rawTopNativeActualPairGradientRoleSmooth432(r:PairRole432):
    ContDiff ℝ ⊤ (fun az:PairAll432=>rawTopNativeActualPairGradientRole432 az.1 az.2 r):=
  pairGradientJointSmooth432.clm_apply contDiff_const

theorem rawTopNativeActualPairGradientRoleCompact432(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀p:PairRole432,∀az:PairAll432,
      ‖az-((fun i j=>(1:Mat2) i j),(0:PairFrame432))‖≤r→
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (fun az:PairAll432=>rawTopNativeActualPairGradientRole432 az.1 az.2 p) az‖≤C:=by
  classical
  let z0:PairAll432:=((fun i j=>(1:Mat2) i j),(0:PairFrame432))
  have h(p:PairRole432):∃r C:ℝ,0<r∧1≤C∧∀az:PairAll432,
      ‖az-z0‖≤r→∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (fun az:PairAll432=>rawTopNativeActualPairGradientRole432 az.1 az.2 p) az‖≤C:=by
    obtain ⟨r,C,hr,hC,hB⟩:=rawTopNativeFixedOuterCompactOrder432
      (fun az:PairAll432=>rawTopNativeActualPairGradientRole432 az.1 az.2 p) z0
      (rawTopNativeActualPairGradientRoleSmooth432 p).contDiffAt K
    exact ⟨r,C,hr,hC,fun az haz=> (hB az (by simpa [dist_eq_norm] using haz)).2⟩
  choose r C hr hC hB using h
  let R:ℝ:=Finset.univ.inf' Finset.univ_nonempty r
  let D:ℝ:=∑p:PairRole432,C p
  have hR:0<R:=by
    obtain ⟨p,hp,he⟩:=Finset.exists_mem_eq_inf' (s:=Finset.univ) Finset.univ_nonempty r
    change 0<Finset.univ.inf' Finset.univ_nonempty r
    rw [he]
    exact hr p
  have hD:1≤D:=by
    let p:PairRole432:=.inl 0
    exact (hC p).trans (Finset.single_le_sum (f:=C) (fun q _=>by linarith [hC q]) (Finset.mem_univ p))
  refine ⟨R,D,hR,hD,?_⟩
  intro p az haz k hk
  have hRp:R≤r p:=Finset.inf'_le r (Finset.mem_univ p)
  exact (hB p az (haz.trans hRp) k hk).trans (Finset.single_le_sum (f:=C) (fun q _=>by linarith [hC q]) (Finset.mem_univ p))

section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "B"=>ActualOldBasedMatrixBank432 I
local notation "X"=>B×Z

def rawTopNativeActualPairAmbientRestrict432(x u:I)(o:FrameOrder):X→L[ℝ]PairAll432:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun az=>(az.1 x u o,pairRestrict432 x u az.2)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem rawTopNativeActualPairAmbientRestrictNorm432(x u:I)(o:FrameOrder):
    ‖rawTopNativeActualPairAmbientRestrict432 x u o‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro az
  rw [one_mul]
  change max ‖az.1 x u o‖ ‖pairRestrict432 x u az.2‖≤max ‖az.1‖ ‖az.2‖
  apply max_le
  · let F:I→I→FrameOrder→Fin 2→Fin 2→ℂ:=az.1
    have h1:∀x:I,‖F x‖≤‖F‖:=
      (@pi_norm_le_iff_of_nonneg I (fun _=>I→FrameOrder→Fin 2→Fin 2→ℂ) _ (fun _=>inferInstance)
        F ‖F‖ (norm_nonneg F)).mp le_rfl
    have h2:∀u:I,‖F x u‖≤‖F‖:=(pi_norm_le_iff_of_nonneg (norm_nonneg F)).mp (h1 x)
    have h3:∀o:FrameOrder,‖F x u o‖≤‖F‖:=(pi_norm_le_iff_of_nonneg (norm_nonneg F)).mp (h2 u)
    exact (h3 o).trans (le_max_left _ _)
  · exact (pairRestrictNorm432 x u az.2).trans (le_max_right _ _)

theorem rawTopNativeActualPairAmbientFlat432(x u:I)(o:FrameOrder):
    rawTopNativeActualPairAmbientRestrict432 x u o (actualOldBasedFlatBank432 (I:=I),0)=
      ((fun i j=>(1:Mat2) i j),(0:PairFrame432)):=by
  apply Prod.ext
  · rfl
  · change pairRestrict432 x u 0=0
    rw [map_zero]

theorem rawTopNativeActualPairRoleUniformI432(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
      ∀(x u:I)(o:FrameOrder)(p:PairRole432)(az:ActualOldBasedMatrixBank432 I×FrameVec I),
      ‖az-(actualOldBasedFlatBank432 (I:=I),0)‖≤r→∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>
        rawTopNativeActualPairGradientRole432 (az.1 x u o) (pairRestrict432 x u az.2) p) az‖≤C:=by
  obtain ⟨r,C,hr,hC,hcap⟩:=rawTopNativeActualPairGradientRoleCompact432 K
  refine ⟨r,C,hr,hC,?_⟩
  intro I _ _ _ x u o p az haz k hk
  let P:=rawTopNativeActualPairAmbientRestrict432 x u o
  let f:=fun q:PairAll432=>rawTopNativeActualPairGradientRole432 q.1 q.2 p
  have hP:‖P‖≤1:=rawTopNativeActualPairAmbientRestrictNorm432 x u o
  have hz:‖P az-((fun i j=>(1:Mat2) i j),(0:PairFrame432))‖≤r:=by
    rw [←rawTopNativeActualPairAmbientFlat432 x u o,←map_sub]
    exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)).trans haz
  change ‖iteratedFDeriv ℝ k (f∘P) az‖≤C
  exact (rawTopNativeLocalLinearJetNormAt432 P hP f az k
    ((rawTopNativeActualPairGradientRoleSmooth432 p).contDiffAt.of_le (by simp))).trans (hcap p (P az) hz k hk)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPairGradientRoleCompact432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualPairRoleUniformI432
