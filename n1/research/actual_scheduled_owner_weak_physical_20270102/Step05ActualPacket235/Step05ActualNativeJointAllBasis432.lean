import Step05ActualNativeRawJointNoiseMultivariate432
import Step05ActualNativeLocalOccurrencePullback432

/-! The actual original joint physical fine/frame/coarse input is
identified with its complete tagged numbered stored coordinates.
Every physical basis slot appears exactly once and has sup norm≤1.
This is the literal input of the original noise and full prior action. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators ContDiff Topology
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "X"=>RawTopActualJointAllInput432 N M
abbrev RawTopNativeJointAllSlot432:=((Link N.val×Fin 3) ⊕ ((Site M.val×Fin 3) ⊕ (Link M.val×Fin 3)))
local notation "S"=>RawTopNativeJointAllSlot432 N M
local instance : DecidableEq S:=Classical.decEq _

def rawTopNativeJointAllRead432(p:X):S→ℝ
  | .inl i=>p.1 i
  | .inr (.inl i)=>p.2.1 i
  | .inr (.inr i)=>p.2.2 i

def rawTopNativeJointAllPack432(q:S→ℝ):X:=
  (fun i=>q (.inl i),(fun i=>q (.inr (.inl i)),fun i=>q (.inr (.inr i))))

theorem rawTopNativeJointAllPackRead432(p:X):rawTopNativeJointAllPack432 N M (rawTopNativeJointAllRead432 N M p)=p:=by
  rfl

theorem rawTopNativeJointAllReadPack432(q:S→ℝ):rawTopNativeJointAllRead432 N M (rawTopNativeJointAllPack432 N M q)=q:=by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def rawTopNativeJointAllPackCLM432:(S→ℝ)→L[ℝ]X:=
  LinearMap.toContinuousLinearMap {
    toFun:=rawTopNativeJointAllPack432 N M
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }

theorem rawTopNativeJointAllPackNorm432:‖rawTopNativeJointAllPackCLM432 N M‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  rw [one_mul]
  change max ‖(fun i:Link N.val×Fin 3=>q (.inl i))‖
    (max ‖(fun i:Site M.val×Fin 3=>q (.inr (.inl i)))‖ ‖(fun i:Link M.val×Fin 3=>q (.inr (.inr i)))‖)≤‖q‖
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i=>norm_le_pi_norm q (.inl i))
  · apply max_le
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i=>norm_le_pi_norm q (.inr (.inl i)))
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (fun i=>norm_le_pi_norm q (.inr (.inr i)))

def rawTopNativeJointAllReadCLM432:X→L[ℝ](S→ℝ):=
  LinearMap.toContinuousLinearMap {
    toFun:=rawTopNativeJointAllRead432 N M
    map_add':=by
      intro p q
      funext i
      rcases i with i|i
      · rfl
      · cases i <;>rfl
    map_smul':=by
      intro a p
      funext i
      rcases i with i|i
      · rfl
      · cases i <;>rfl }

theorem rawTopNativeJointAllReadNorm432:‖rawTopNativeJointAllReadCLM432 N M‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro p
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rcases i with i|i
  · exact (norm_le_pi_norm p.1 i).trans (norm_fst_le p)
  · rcases i with i|i
    · exact (norm_le_pi_norm p.2.1 i).trans ((norm_fst_le p.2).trans (norm_snd_le p))
    · exact (norm_le_pi_norm p.2.2 i).trans ((norm_snd_le p.2).trans (norm_snd_le p))

def rawTopNativeJointAllBasis432(i:S):X:=rawTopNativeJointAllPack432 N M (Pi.single i 1)

theorem rawTopNativeJointAllBasisNorm432(i:S):‖rawTopNativeJointAllBasis432 N M i‖≤1:=by
  have h:‖(Pi.single i 1:S→ℝ)‖≤1:=by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).2
    intro j
    by_cases hj:j=i <;>simp [Pi.single_apply,hj]
  exact ((rawTopNativeJointAllPackCLM432 N M).le_opNorm _).trans (by nlinarith [rawTopNativeJointAllPackNorm432 N M,norm_nonneg (rawTopNativeJointAllPackCLM432 N M),norm_nonneg (Pi.single i 1:S→ℝ)])

theorem rawTopNativeJointAllBasisExpand432(p:X):
    (∑i:S,(rawTopNativeJointAllRead432 N M p i) • rawTopNativeJointAllBasis432 N M i)=p:=by
  let P:=rawTopNativeJointAllPackCLM432 N M
  have h:(∑i:S,(rawTopNativeJointAllRead432 N M p i) • rawTopNativeJointAllBasis432 N M i)=
      P (∑i:S,(rawTopNativeJointAllRead432 N M p i) • Pi.single i 1):=by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _=>by rw [map_smul];rfl)
  rw [h]
  have he:(∑i:S,(rawTopNativeJointAllRead432 N M p i) • Pi.single i 1)=rawTopNativeJointAllRead432 N M p:=by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi;simp [Pi.single_apply,Ne.symm hi]
    · simp
  rw [he]
  exact rawTopNativeJointAllPackRead432 N M p

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllPackNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllReadNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllBasisNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointAllBasisExpand432
