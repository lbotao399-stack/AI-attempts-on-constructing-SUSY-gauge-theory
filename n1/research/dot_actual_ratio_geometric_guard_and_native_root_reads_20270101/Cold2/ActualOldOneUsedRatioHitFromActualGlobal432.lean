import B7ActualOldOneUsedRatio432

/-! Direct actual old one-Used ratio hHit reentry from the literal
full global-active positive endpoint-root sum. Restrict endpoints
ONLY; original ordered full Gram/window label and actual coefficient
preserved, every coincident endpoint multiplicity retained. No
arbitrary new envelope callback. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{R I Γ:Type}[Fintype I][DecidableEq I][Fintype R][Fintype Γ]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)(L:ℕ)(r:ℝ)
variable (lab:Γ↪RatioLabel Col I)
variable (hEnds:∀γ i,i∈ratioEndpoints (lab γ)→i∈A.used)
local notation "Gram"=>fullSelectedGram A.w A.rows
local notation "Src"=>fullSelectedSource A.w A.rows
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) L r
local notation "g"=>(Real.sqrt A.y)⁻¹
local notation "Labs"=>actualOldOneUsedRatioLabels432 A lab hEnds

theorem actualOldOneUsedRatioPriceExact432(β:ℂ)(γ:Γ):
    actualOldOneUsedRatioX432 A L r lab hEnds β γ=
      ratioPrice Gram Win Src β g A.w.loc (lab γ):=by
  unfold actualOldOneUsedRatioX432 ratioPrice
  have h:=actualOldOneUsedRatioCoefficient_exact432 A L r β (lab γ) (hEnds γ)
  unfold actualOldOneUsedRatioCoefficient432 at h
  change Real.sqrt ‖ratioCoefficient Gram Win Src β g (actualOldRatioUsedLoc432 A)
    (actualOldRatioRestrictLabel432 A.used (lab γ) (hEnds γ))‖=
      Real.sqrt ‖ratioCoefficient Gram Win Src β g A.w.loc (lab γ)‖
  rw [h]

theorem actualOldOneUsedRatioEndpointMembership432(γ:Γ)(i:A.used):
    i∈ratioEndpoints (Labs γ)↔i.val∈ratioEndpoints (lab γ):=by
  have hmap:=actualOldRatioRestrictEndpoints432 A.used (lab γ) (hEnds γ)
  change (ratioEndpoints (Labs γ)).map Subtype.val=ratioEndpoints (lab γ) at hmap
  rw [←hmap,List.mem_map]
  constructor
  · intro hi
    exact ⟨i,hi,rfl⟩
  · rintro ⟨j,hj,he⟩
    exact (Subtype.ext he) ▸ hj

/-- The actual original positive endpoint root sum on global
physical active coordinates gives the exact same Used hit. This
is the precise source input for actual B7 pointwise+joint (10.27). -/
theorem actualOldOneUsedRatioHitFromActualGlobal432(β:ℂ)(H:ℝ)
    (hRoot:∀i:I,(∑γ:Γ,if i∈ratioEndpoints (lab γ) then
      ratioPrice Gram Win Src β g A.w.loc (lab γ) else 0)≤H)(i:A.used):
    (∑γ:Γ,if i∈ratioEndpoints (Labs γ) then
      actualOldOneUsedRatioX432 A L r lab hEnds β γ else 0)≤H:=by
  classical
  simp_rw [actualOldOneUsedRatioEndpointMembership432 A lab hEnds,
    actualOldOneUsedRatioPriceExact432 A L r lab hEnds β]
  exact hRoot i.val

theorem actualOldOneUsedRatioCoordinateSmallFromActualGlobal432(β:ℂ)(H Kc:ℝ)
    (reserve:32*H≤1/(2*Kc))
    (hRoot:∀i:I,(∑γ:Γ,if i∈ratioEndpoints (lab γ) then
      ratioPrice Gram Win Src β g A.w.loc (lab γ) else 0)≤H)(i:A.used):
    16*(∑γ:Γ,actualOldOneUsedRatioD432 A lab hEnds γ i*
      actualOldOneUsedRatioX432 A L r lab hEnds β γ)≤1/(2*Kc):=
  actualOldOneUsedRatioCoordinateSmall432 A L r lab hEnds β H Kc reserve
    (actualOldOneUsedRatioHitFromActualGlobal432 A L r lab hEnds β H hRoot) i

end
end Step17Source.Occupied.Marked
