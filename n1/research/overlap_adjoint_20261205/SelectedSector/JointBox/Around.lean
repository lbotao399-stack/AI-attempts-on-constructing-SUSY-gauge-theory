import JointBox.Match

/-! The four actual predictions share the same physical samples and one containing gauge. Only the four displayed site tests need an eligible choice on failure. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualRepairCompatiblePair851 ActualFrameCompletedProjector851
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
variable {M : ℕ+} (step : ActualOrdinaryHistoryStep)
variable (order : Site M.val → FrameOrder)
     (z : Site M.val → FrameVec (ActualOldNativeT0Label432 step.L step.J)) (δF δQ Cn : ℝ)
variable (hδ : δQ ≤ 1) (sm : 0 < 1/2 - 20*δF^2) (β : ℝ)
local notation "NN" => (Nat.toPNat (step.L*M.val) (Nat.mul_pos step.hL M.pos))
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (N:=NN) (M:=M) (step:=step)
  (hNM:=rfl) order z δF δQ Cn
open AxialCopies (distance)
open AxialSupply (Box site curvature)
open PatchPaths (links)
open ActualNativeCurvatureChord851 (chord)
variable [NeZero step.L]
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "A" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "B" => ActualOldNativeT0BondTag432 step.L step.J
local notation "R" => actualOldNativeT0Radius432 step.L step.J
local notation "p" => (2*R+1 : ℕ)
local notation "base" => fineCenter step.L step.hL (n:=step.L*M.val) rfl
variable (U : Config (step.L*M.val))
    (a : Site M.val → ActualOldNativeT0AxialTag432 step.L step.J)
    (d : Link M.val → ActualOldNativeT0BondTag432 step.L step.J)
variable (x : Site M.val) (i j : Fin 4)
    (g : Box ((2*actualOldNativeT0Radius432 step.L step.J+1)+2*step.L) → SU2)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
local notation "Q" => rawPredictor432 G U a d hδ
local notation "P" => (p+2*step.L)
local notation "b" => (base x)
variable (hn : 0 ≤ Cn) (hJ : 0 < step.J) (hQ : 0 < δQ)

def admissible (y : Site M.val) :=
  ¬rawSiteOK432 G U y → rawSiteEligible432 G U y (a y)

include sm hn hJ hQ in
theorem around
    (h0 : admissible step order z δF δQ Cn U a x)
    (hi : admissible step order z δF δQ Cn U a (advance x i))
    (hj : admissible step order z δF δQ Cn U a (advance x j))
    (hij : admissible step order z δF δQ Cn U a (advance (advance x i) j)) :
    (step.L:ℝ)^4 * δQ * chord (plaquetteGroup Q x i j) ≤ 8 * charge step Cn b U g := by
  have a0 : center b origin = base x := lower_center b
  have ai : center b (walk origin i step.L) = base (advance x i) := shifted b step.hL rfl a0 i
  have aj : center b (walk origin j step.L) = base (advance x j) := shifted b step.hL rfl a0 j
  have ak := corner_center step x i j
  obtain ⟨c0,v0⟩ := align step order z δF δQ Cn sm U a b g (lower step.L) a0 hn h0
  obtain ⟨ci,vi⟩ := align step order z δF δQ Cn sm U a b g (side step.L i) ai hn hi
  obtain ⟨cj,vj⟩ := align step order z δF δQ Cn sm U a b g (side step.L j) aj hn hj
  obtain ⟨ck,vk⟩ := align step order z δF δQ Cn sm U a b g (far step.L i j) ak hn hij
  have vk' := (match_far step order z δF δQ Cn U a x i j g ck).trans_le vk
  rw [FrameComparison.face]
  refine cross (x:=c0) (y:=ci) (z:=cj) (w:=ck) (by positivity) ?_ ?_ ?_ ?_
  · exact selected step order z δF δQ Cn hδ U a d b g (lower step.L) (x,i) (side step.L i)
      c0 ci v0 vi a0 hJ
  · exact selected step order z δF δQ Cn hδ U a d b g (side step.L i) (advance x i,j)
      (far step.L i j) ci ck vi vk ai hJ
  · exact selected step order z δF δQ Cn hδ U a d b g (lower step.L) (x,j) (side step.L j)
      c0 cj v0 vj a0 hJ
  · exact selected step order z δF δQ Cn hδ U a d b g (side step.L j) (advance x j,i)
      (far step.L j i) cj ck vj vk' aj hJ

end
end XuGap.JointBox
#print axioms XuGap.JointBox.admissible
#print axioms XuGap.JointBox.around
