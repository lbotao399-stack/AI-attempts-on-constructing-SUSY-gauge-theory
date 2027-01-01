import Step05ActualNativeBlochBlockQuotient432
import Step05ActualNativeJointCellEquiv432
import Step05ActualNativeBlochGaugePhysical432
import Step05ActualNativeBlochOriginalReadEnergy432
import Step05ActualNativePhysicalRowsEnergy432

/-! Same actual physical joint q admits a uniform quotient estimate.
The constant is the fixed cell B divided by the true identity-channel
physical curl/noise price, independent of coarse period. The
gauge witness is a real native field returned by actual cell
bijection, not a complex gauge direction left in the proof. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix ContDiff Topology
open Filter
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
local notation "L"=>step.L
local notation "D"=>Fin step.J→(Fin 4→Fin step.L)
local notation "Y"=>RawTopOriginalJointTangent432 N M→ℝ
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "A"=>ActualFrameInput N.val
local notation "V"=>actualOldPhysicalInsertedField432 (fun (_:Link N.val)=>(1:SU2))

def rawTopNativePhysicalFixedCellB432(step:ActualOrdinaryHistoryStep):ℝ:=
  Classical.choose (rawTopNativeBlockQuotientUniform432 step.L step.hL
    (fun d:ActualFirstVariableOffsetChoice step.L step.J=>fun i=>actualFirstVariableOffset step.L step.J d i+(((step.L-1)/2:ℕ):ℤ)))

theorem rawTopNativePhysicalQuotientByCell432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:D,member e (decode e d)=T.member d)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(p:Y):
    let η:=min (row.cdfine/(16*(Fintype.card RawTopOrdinarySignedChannel432:ℝ))) step.κ
    ∃q:RawTopOriginalGaugeSite432 N→ℝ,
      ∑j:RawTopOriginalJointTangent432 N M,(p j-(rawTopOriginalRtot432 N M G*ᵥq) j)^2≤
      (rawTopNativePhysicalFixedCellB432 step/η)*(p⬝ᵥ(rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut*ᵥp)):=by
  intro η
  let B:=rawTopNativePhysicalFixedCellB432 step
  let offset:=rawTopNativeBlockActualOffset432 T
  have ho:offset=(fun d:ActualFirstVariableOffsetChoice step.L step.J=>fun i=>actualFirstVariableOffset step.L step.J d i+(((step.L-1)/2:ℕ):ℤ)):=by
    funext d;exact rawTopNativeBlockActualOffsetEq432 T d
  have hB:0<B:=(Classical.choose_spec (rawTopNativeBlockQuotientUniform432 step.L step.hL _)).1
  have hfloor(c:Fin 3):∃q:RawTopCoarseFourierSite432 M.val→RawTopBlochCell432 L→ℂ,
      ∑y,∑i,‖rawTopNativeBlockOfJoint432 (hNM:=hNM) p c y i-rawTopNativeBlockGauge432 L step.hL offset q y i‖^2≤
      B*∑y,∑j,‖rawTopNativeBlockRead432 L step.hL offset (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c) y j‖^2:=by
    unfold B rawTopNativePhysicalFixedCellB432
    rw [ho]
    exact (Classical.choose_spec (rawTopNativeBlockQuotientUniform432 step.L step.hL _)).2 M.val (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c)
  choose q hq using hfloor
  let Q:=rawTopNativeGaugeRealField432 (hNM:=hNM) q
  let R:=rawTopOriginalRtot432 N M G
  refine ⟨Q,?_⟩
  rw [rawTopNativeJointCellSum432 (hNM:=hNM)]
  have hr(y:RawTopCoarseFourierSite432 M.val)(i:RawTopBlochSlot432 L)(c:Fin 3):
      (R*ᵥQ) (rawTopNativeJointCellOf432 (hNM:=hNM) y i c)=
      (rawTopNativeBlockGauge432 L step.hL offset (q c) y i).re:=by
    let z:=(E).symm y
    have hh:=rawTopNativeGaugeBlockPhysical432 (hNM:=hNM) T axialDecode member decode δF δQ Cn q c z i hMember
    cases i with
    | inl x=>rcases x with ⟨r,j⟩;simpa [z,rawTopNativeJointCellOf432,Q,R,offset] using hh.symm
    | inr x=>simpa [z,rawTopNativeJointCellOf432,Q,R,offset] using hh.symm
  change (∑y:RawTopCoarseFourierSite432 M.val,∑i:RawTopBlochSlot432 L,∑c:Fin 3,
    (p (rawTopNativeJointCellOf432 (hNM:=hNM) y i c)-(R*ᵥQ) (rawTopNativeJointCellOf432 (hNM:=hNM) y i c))^2)≤_
  simp_rw [hr]
  have hp(y:RawTopCoarseFourierSite432 M.val)(i:RawTopBlochSlot432 L)(c:Fin 3):
      (p (rawTopNativeJointCellOf432 (hNM:=hNM) y i c)-
        (rawTopNativeBlockGauge432 L step.hL offset (q c) y i).re)^2≤
      ‖rawTopNativeBlockOfJoint432 (hNM:=hNM) p c y i-rawTopNativeBlockGauge432 L step.hL offset (q c) y i‖^2:=by
    rw [rawTopNativeBlockOfJointCell432]
    have hh:=Complex.abs_re_le_norm ((p (rawTopNativeJointCellOf432 (hNM:=hNM) y i c):ℂ)-
        rawTopNativeBlockGauge432 L step.hL offset (q c) y i)
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    exact (by rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh 2)
  have hA:=Finset.sum_le_sum (s:=Finset.univ) (fun y _=>Finset.sum_le_sum (s:=Finset.univ)
    (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun c _=>hp y i c)))
  refine hA.trans ?_
  -- reorder the remaining finite slots and apply each actual color witness.
  have hs:(∑y:RawTopCoarseFourierSite432 M.val,∑i:RawTopBlochSlot432 L,∑c:Fin 3,
      ‖rawTopNativeBlockOfJoint432 (hNM:=hNM) p c y i-rawTopNativeBlockGauge432 L step.hL offset (q c) y i‖^2)≤
      ∑c:Fin 3,B*∑y,∑j,‖rawTopNativeBlockRead432 L step.hL offset (rawTopNativeBlockOfJoint432 (hNM:=hNM) p c) y j‖^2:=by
    calc
      _=∑c:Fin 3,∑y:RawTopCoarseFourierSite432 M.val,∑i:RawTopBlochSlot432 L,
          ‖rawTopNativeBlockOfJoint432 (hNM:=hNM) p c y i-rawTopNativeBlockGauge432 L step.hL offset (q c) y i‖^2:=by
        calc
          _=∑y:RawTopCoarseFourierSite432 M.val,∑c:Fin 3,∑i:RawTopBlochSlot432 L,
              ‖rawTopNativeBlockOfJoint432 (hNM:=hNM) p c y i-rawTopNativeBlockGauge432 L step.hL offset (q c) y i‖^2:=by
            apply Finset.sum_congr rfl
            intro y _
            exact Finset.sum_comm
          _=_:=Finset.sum_comm
      _≤_:=Finset.sum_le_sum (fun c _=>hq c)
  refine hs.trans ?_
  unfold offset
  simp_rw [rawTopNativeBlockReadEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember p,←Finset.mul_sum]
  have hE:=rawTopNativePhysicalRowsEnergy432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos steps row cut hcd hκ hcap p
  have hη:0<η:=lt_min (div_pos hcd (by positivity)) hκ
  have hsum:(∑c:Fin 3,((∑x:Site N.val,∑i:Fin 4,∑j:Fin 4,(curl (fun e=>p (.inl (e,c))) x i j)^2)+
      ∑e:Link M.val,(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2))=
      (∑x:Site N.val,∑c:Fin 3,∑i:Fin 4,∑j:Fin 4,(curl (fun e=>p (.inl (e,c))) x i j)^2)+
      ∑e:Link M.val,∑c:Fin 3,(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2:=by
    rw [Finset.sum_add_distrib,Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun c:Fin 3=>fun e:Link M.val=>(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2)]
  rw [hsum]
  let Energy:= (∑x:Site N.val,∑c:Fin 3,∑i:Fin 4,∑j:Fin 4,(curl (fun e=>p (.inl (e,c))) x i j)^2)+
    ∑e:Link M.val,∑c:Fin 3,(rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p)^2
  let vQ:=p⬝ᵥ(rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut*ᵥp)
  change η*Energy≤vQ at hE
  have hE':Energy≤vQ/η:=(le_div_iff₀ hη).2 (by rw [mul_comm]; exact hE)
  change B*Energy≤B/η*vQ
  exact (mul_le_mul_of_nonneg_left hE' hB.le).trans_eq (by ring)

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalQuotientByCell432
