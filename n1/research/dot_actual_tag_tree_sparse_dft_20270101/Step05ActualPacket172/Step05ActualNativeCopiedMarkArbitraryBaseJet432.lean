import Step05ActualNativeCopiedFineMarkMixedPath432
import Step05ActualNativeLocalWeightedProductJet432

/-! True sparse copied external/one-hot inner derivative at arbitrary
physical background. Unlike centeredReplica exact deletion, inactive
stored factors need not be identity: retain every original factor as
constant unitary, assign zero positive-order budget. Ordered Leibniz
price counts only genuine external crossing or fine marked occurrence.
This also applies to one frozen gauge rotation of the physical base.
-/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualReplicaParent851 XuGap.ActualReplicaStraight851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "X"=>ActualFrameInput n
local notation "Y"=>ActualFrameInput m×ℝ

theorem rawTopNativeCopiedMarkInactiveFactor432(L:ℕ)(U:Config n)(e:Link n)(b:X)
    (hmark:∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)(d:RawTopNativePhysicalDescriptor432 n)
    (hInactive:rawTopNativeCopiedFineMarkKeep432 L e d=false):
    rawTopNativeTwoStageWordMatrix432 U [d]∘rawTopNativeCopiedFineMarkPullback432 (m:=m) L b=
      (fun _ : Y=>if d.2 then fundamental (U d.1) else fundamental ((U d.1)⁻¹)):=by
  funext p
  have hn:¬(crosses L d.1.1 d.1.2 ∨ d.1=e):=of_decide_eq_false hInactive
  have hc:¬crosses L d.1.1 d.1.2:=fun h=>hn (Or.inl h)
  have he:d.1≠e:=fun h=>hn (Or.inr h)
  have h0:(fun c:Fin 3=>rawTopNativeCopiedExternalInput432 (n:=n) L p.1 (d.1,c))=0:=by
    funext c
    change (if crosses L d.1.1 d.1.2 then p.1 ((physicalParent (m:=m) L d.1.1,d.1.2),c) else 0)=0
    simp [hc]
  have h1:(fun c:Fin 3=>(p.2•b) (d.1,c))=0:=by funext c;simp [hmark d.1 he c]
  change rawTopNativeTwoStageWordMatrix432 U [d] (rawTopNativeCopiedFineMarkPullback432 L b p)=_
  rw [rawTopNativeTwoStageWordMatrixGroup432]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  unfold rawTopNativeInsertedDescriptorGroup432 actualOldPhysicalInsertedField432
  have h0':(fun c:Fin 3=>(rawTopNativeCopiedFineMarkPullback432 L b p).1 (d.1,c))=0:=h0
  have h1':(fun c:Fin 3=>(rawTopNativeCopiedFineMarkPullback432 L b p).2 (d.1,c))=0:=h1
  rw [h0',h1',actualOldFrameExpGroupZero432]
  split <;>simp

theorem rawTopNativeCopiedMarkArbitraryBaseUniform432(K:ℕ):
    ∃D:ℝ,1≤D∧∀(n m:ℕ)[NeZero n][NeZero m],∀(L:ℕ)(U:Config n)(e:Link n)(b:ActualFrameInput n),
      ‖b‖≤1→(∀l:Link n,l≠e→∀c:Fin 3,b (l,c)=0)→∀ds:List (RawTopNativePhysicalDescriptor432 n),
      ∀p:ActualFrameInput m×ℝ,‖p‖≤1→∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (rawTopNativeTwoStageWordMatrix432 U ds∘rawTopNativeCopiedFineMarkPullback432 (m:=m) L b) p‖≤
        (3*D*((rawTopNativeCopiedFineMarkDescriptors432 L e ds).length:ℝ))^k:=by
  obtain ⟨D,hD,hWord⟩:=rawTopNativeTwoStageWordUniformOrder432 K
  refine ⟨D,hD,?_⟩
  intro n m _ _ L U e b hb hmark ds p hp k hk
  let Q:=rawTopNativeCopiedFineMarkPullback432 (m:=m) L b
  let F:=fun d:RawTopNativePhysicalDescriptor432 n=>rawTopNativeTwoStageWordMatrix432 U [d]∘Q
  let price:=fun d:RawTopNativePhysicalDescriptor432 n=>if rawTopNativeCopiedFineMarkKeep432 L e d then 3*D else 0
  let fs:=ds.map (fun d=>(F d,price d))
  have hQ:‖Q‖≤1:=rawTopNativeCopiedFineMarkPullbackNorm432 L b hb
  have hQp:‖Q p‖≤1:=(Q.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans hp)
  have hF:∀d,ContDiffAt ℝ K (F d) p:=fun d=>((rawTopNativeTwoStageWordSmooth432 U [d]).comp Q.contDiff).contDiffAt.of_le (by simp)
  have hPrice:∀d,0≤price d:=fun d=>by unfold price;split <;>positivity
  have hJet:∀d,∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j (F d) p‖≤(price d)^j:=by
    intro d j hj
    by_cases h:rawTopNativeCopiedFineMarkKeep432 L e d=true
    · have hh:=rawTopNativeLocalLinearJetNormAt432 Q hQ (rawTopNativeTwoStageWordMatrix432 U [d]) p j
        ((rawTopNativeTwoStageWordSmooth432 U [d]).contDiffAt.of_le (by simp))
      refine hh.trans ?_
      simpa [price,h,List.length_singleton,←mul_pow,mul_comm,mul_left_comm,mul_assoc] using hWord n U [d] (Q p) hQp j hj
    · have hn:rawTopNativeCopiedFineMarkKeep432 L e d=false:=Bool.eq_false_of_not_eq_true h
      have hfd:F d=(fun _ :ActualFrameInput m×ℝ=>if d.2 then fundamental (U d.1) else fundamental ((U d.1)⁻¹)):=
        rawTopNativeCopiedMarkInactiveFactor432 L U e b hmark d hn
      rw [hfd]
      unfold price
      rw [hn]
      simp only [Bool.false_eq_true,if_false]
      by_cases hj0:j=0
      · subst j
        rw [norm_iteratedFDeriv_zero,pow_zero]
        split <;> exact (fund_norm_one _).le
      · rw [iteratedFDeriv_const_of_ne hj0]
        simp [hj0]
  have hfsD:∀f∈fs,0≤f.2:=by intro f hf;obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf;exact hPrice d
  have hfsF:∀f∈fs,ContDiffAt ℝ K f.1 p:=by intro f hf;obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf;exact hF d
  have hfsJ:∀f∈fs,∀j:ℕ,j≤K→‖iteratedFDeriv ℝ j f.1 p‖≤f.2^j:=by
    intro f hf;obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf;exact hJet d
  have he:rawTopNativeTwoStageWordMatrix432 U ds∘Q=rawTopNativeOrderedFunctionProduct432 (fs.map Prod.fst):=by
    unfold fs
    simp only [List.map_map,Function.comp_def,Prod.fst]
    clear hfsD hfsF hfsJ
    funext a
    induction ds with
    | nil=>rfl
    | cons d dt ih=>
      change rawTopNativeTwoStageWordMatrix432 U ([d]++dt) (Q a)=F d a*rawTopNativeOrderedFunctionProduct432 (dt.map F) a
      rw [rawTopNativeTwoStageWordMatrixAppend432,ih]
      rfl
  have hsum:(fs.map Prod.snd).sum=3*D*((rawTopNativeCopiedFineMarkDescriptors432 L e ds).length:ℝ):=by
    unfold fs rawTopNativeCopiedFineMarkDescriptors432
    simp only [List.map_map,Function.comp_def,Prod.snd]
    clear hfsD hfsF hfsJ he
    induction ds with
    | nil=>simp
    | cons d dt ih=>
      simp only [List.map_cons,List.sum_cons,List.filter_cons]
      rw [ih]
      unfold price
      by_cases h:rawTopNativeCopiedFineMarkKeep432 L e d=true <;>simp [h] <;>ring
  rw [he,←hsum]
  exact rawTopNativeOrderedLocalProductWeightedJet432 K fs p hfsD hfsF hfsJ k hk

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCopiedMarkArbitraryBaseUniform432
