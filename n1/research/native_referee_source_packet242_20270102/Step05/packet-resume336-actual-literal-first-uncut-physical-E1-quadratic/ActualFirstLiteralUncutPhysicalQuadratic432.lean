import ActualFirstPhysicalFineWilsonQuadratic432
import ActualFirstLiteralTaggedNoiseQuadratic432
import Step05ActualNativePriorUnsignedCore432

/-! The exact complete finite first uncut Wilson+soft-noise radial
quadratic from the literal actual signed physical table. Fine positive
plaquettes occur once, and soft noise retains the full 384 signed
channel roster. Every term uses the same original selected raw Q
and actual signed coarse link. No fitted energy or independent E1. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Topology
open Filter
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
variable {N M:ℕ+}{step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "H" => ActualOldNativeSignedPhysicalChannel432
local notation "IP" => ActualOldNativeT0Label432 step.L step.J
local notation "TA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "TB" => ActualOldNativeT0BondTag432 step.L step.J
local notation "Face" => Site (N*2).val × HistTwo
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local instance : Nonempty (ActualOldNativeT0BondTag432 step.L step.J):=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL

variable (order:ActualOldNativeSignedPhysicalChannel432→Site M.val→FrameOrder)
  (z:ActualOldNativeSignedPhysicalChannel432→Site M.val→FrameVec (ActualOldNativeT0Label432 step.L step.J))
  (a:ActualOldNativeSignedPhysicalChannel432→Site M.val→ActualOldNativeT0AxialTag432 step.L step.J)
  (b:ActualOldNativeSignedPhysicalChannel432→Link M.val→ActualOldNativeT0BondTag432 step.L step.J)
  (δF δQ Cn:ℝ)(hδQ:δQ≤1)
  (r:Site N.val→Site (N*2).val)(A:ActualFrameInput (N*2).val)(B:ActualFrameInput M.val)

def actualFirstLiteralUncutFineCost432 (p:Face)(t:ℝ):ℝ:=
  1-(1/2:ℝ)*traceReal (plaquette (actualOldPhysicalInsertedField432 (fun _=>1) (t • A)) p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))

def actualFirstLiteralUncutNoiseCost432(h:H)(e:Link M.val)(t:ℝ):ℝ:=
  let G:=actualFirstLiteralTaggedGeometry432 (hNM:=hNM) (order h) (z h) δF δQ Cn
  let U:=actualOldNativeSignedPhysicalField432 h (actualOldPhysicalInsertedField432 (fun _=>1) (t • B)) e
  let Q:=rawPredictor432 G
      (actualOldNativeSignedPhysicalField432 h (actualFirstCompactNativeMIDField432 N r A t)) (a h) (b h) hδQ e
  1-(1/2:ℝ)*traceReal (fundamental (U*Q⁻¹))

def actualFirstLiteralUncutNoiseLinear432(h:H)(e:Link M.val)(c:Fin 3):ℝ:=
  let P:=actualOldNativeLiteralT0432 (N:=N) (M:=M) step.L step.J hNM (order h) (z h)
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J P step.hL hNM e
  let T:=actualFirstCompactSignedInput432 h (actualFirstCompactNativeMIDScalarTangent432 N r A)
  actualFirstCompactSignedInput432 h B (e,c)-
    actualFirstRecordRootedBondLinear432 D (fun l=>T (l,c))

def actualFirstLiteralUncutPhysicalAction432(κ:ℝ)(t:ℝ):ℝ:=
  (∑p:Face,actualFirstLiteralUncutFineCost432 A p t)+
    (κ/384)*∑h:H,∑e:Link M.val,
      actualFirstLiteralUncutNoiseCost432 (hNM:=hNM) order z a b δF δQ Cn hδQ r A B h e t

def actualFirstLiteralUncutPhysicalS2432(κ:ℝ):ℝ:=
  (∑p:Face,(1/2:ℝ)*∑c:Fin 3,(curl (fun e=>A (e,c)) p.1
    (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))^2)+
    (κ/384)*∑h:H,∑e:Link M.val,(1/2:ℝ)*∑c:Fin 3,
      (actualFirstLiteralUncutNoiseLinear432 (hNM:=hNM) order z r A B h e c)^2

theorem actualFirstLiteralSignedChannelCard432:Fintype.card ActualOldNativeSignedPhysicalChannel432=384:=by
  norm_num [ActualOldNativeSignedPhysicalChannel432,Fintype.card_prod,Fintype.card_perm,Fintype.card_fun]

theorem actualFirstLiteralUncutPhysicalQuadratic432(κ:ℝ)(hδ:0<δF)(hQ:0<δQ):
    Tendsto (fun t:ℝ=>actualFirstLiteralUncutPhysicalAction432 (hNM:=hNM) order z a b δF δQ Cn hδQ r A B κ t/t^2)
      (𝓝[≠] 0) (𝓝 (actualFirstLiteralUncutPhysicalS2432 (hNM:=hNM) order z r A B κ)):=by
  have hF(p:Face):Tendsto (fun t:ℝ=>actualFirstLiteralUncutFineCost432 A p t/t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ)*∑c:Fin 3,(curl (fun e=>A (e,c)) p.1
        (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))^2)):=
    actualFirstPhysicalFineWilsonQuadratic432 A p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)
  have hN(h:H)(e:Link M.val):Tendsto
      (fun t:ℝ=>actualFirstLiteralUncutNoiseCost432 (hNM:=hNM) order z a b δF δQ Cn hδQ r A B h e t/t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ)*∑c:Fin 3,(actualFirstLiteralUncutNoiseLinear432 (hNM:=hNM) order z r A B h e c)^2)):=
    actualFirstLiteralTaggedNoiseQuadratic432 (hNM:=hNM) (order h) (z h) δF δQ Cn
      (a h) (b h) hδQ hδ hQ e r h A B
  have hFs:=tendsto_finset_sum Finset.univ (fun p _=>hF p)
  have hNs:=tendsto_finset_sum Finset.univ (fun h _=>tendsto_finset_sum Finset.univ (fun e _=>hN h e))
  have h:=hFs.add (tendsto_const_nhds.mul hNs : Tendsto (fun t=>(κ/384)*_) _ _)
  apply h.congr'
  filter_upwards [] with t
  unfold actualFirstLiteralUncutPhysicalAction432
  have eF:(∑p:Face,actualFirstLiteralUncutFineCost432 A p t/t^2)=
      (∑p:Face,actualFirstLiteralUncutFineCost432 A p t)/t^2:=by rw [Finset.sum_div]
  have eN:(∑h:H,∑e:Link M.val,actualFirstLiteralUncutNoiseCost432 (hNM:=hNM) order z a b δF δQ Cn hδQ r A B h e t/t^2)=
      (∑h:H,∑e:Link M.val,actualFirstLiteralUncutNoiseCost432 (hNM:=hNM) order z a b δF δQ Cn hδQ r A B h e t)/t^2:=by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_div]
  rw [eF,eN]
  ring

theorem actualFirstLiteralUncutPhysicalS2Squares432(κ:ℝ)(hκ:0≤κ):
    actualFirstLiteralUncutPhysicalS2432 (hNM:=hNM) order z r A B κ=
      (1/2:ℝ)*((∑p:Face,∑c:Fin 3,(curl (fun e=>A (e,c)) p.1
        (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))^2)+
        ∑h:H,∑e:Link M.val,∑c:Fin 3,
        ((1/Real.sqrt 384)*Real.sqrt κ*actualFirstLiteralUncutNoiseLinear432 (hNM:=hNM) order z r A B h e c)^2):=by
  have hs:((1/Real.sqrt 384)*Real.sqrt κ)^2=κ/384:=by
    rw [mul_pow,div_pow,one_pow,Real.sq_sqrt (by norm_num:0≤(384:ℝ)),Real.sq_sqrt hκ]
    ring
  unfold actualFirstLiteralUncutPhysicalS2432
  have he(h:H)(e:Link M.val)(c:Fin 3):
      ((1/Real.sqrt 384)*Real.sqrt κ*actualFirstLiteralUncutNoiseLinear432 (hNM:=hNM) order z r A B h e c)^2=
      (κ/384)*(actualFirstLiteralUncutNoiseLinear432 (hNM:=hNM) order z r A B h e c)^2:=by
    rw [mul_pow,hs]
  simp_rw [he]
  simp_rw [←Finset.mul_sum]
  ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralSignedChannelCard432
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralUncutPhysicalQuadratic432
#print axioms Step17Source.Occupied.Marked.actualFirstLiteralUncutPhysicalS2Squares432
