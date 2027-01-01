import ActualPaperNativeFrozenCharge432
import ActualPaperWilsonSmoothGas432
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 700000
variable {n:Side}
/-- Genuine physical packet payload: the protected inventory must consist
of true flags; boundary-good clipping is left for native `Scree.clamp`.
Frozen charge only changes inactive inputs, never on the old admitted mask. -/
def actualPaperNativeFrozenPacket432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)(U:Config SU.group n):ℝ:=
  if Spark (pad b) I∧I⊆flags b.threshold U then
    Real.exp (-β*actualPaperFrozenCharge432 c b I U)*actualPaperNativeCutoffComponent432 r I U else 0
/-- Local inventory flag test and exact frozen charge provide actual
LocalOn physical region, including off the clamp-good domain. -/
theorem actualPaperNativeFrozenPacketLocal432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)(h:Decent c b):
    LocalOn (region b I) (actualPaperNativeFrozenPacket432 c b β r I):=by
  intro U V hUV
  have hP:=actualPaperFrozenProtectLocal432 (G:=SU.group) b h.radius I U V hUV
  have hP':I⊆flags b.threshold U↔I⊆flags b.threshold V:=decide_eq_decide.mp hP
  have hcut:=actualPaperNativeCutoffComponentLocal432 r I U V (agrees_mono hUV (subset_region b I))
  unfold actualPaperNativeFrozenPacket432
  rw [actualPaperFrozenChargeLocal432 c b I h U V hUV,hcut]
  simp only [hP']
/-- Native protect premise: nonzero payload means actual true inventory. -/
theorem actualPaperNativeFrozenPacketProtect432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)(U:Config SU.group n)
    (h:actualPaperNativeFrozenPacket432 c b β r I U≠0):I⊆flags b.threshold U:=by
  by_contra hn
  apply h
  simp [actualPaperNativeFrozenPacket432,hn]
/-- On the exact original admitted component, frozen local payload equals
old smooth startup K at its true registry code. -/
theorem actualPaperNativeFrozenPacketEq432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)(h:Decent c b)
    (U:Config SU.group n)(hI:I∈parts b (flags b.threshold U)):
    actualPaperNativeFrozenPacket432 c b β r I U=
      (actualPaperSmoothStartupRaw432 n c b β r).K (Start.code b I) U:=by
  have hL:=Ac.lives (pad b) (flags b.threshold U) hI
  have hF:=coverage b _ hI
  unfold actualPaperNativeFrozenPacket432
  rw [if_pos ⟨hL.2,hL.1⟩,actualPaperFrozenChargeEq432 c b I h U hF]
  change _=(Start.raw SU.group n c b β).K (Start.code b I) U*actualPaperNativeCutoffComponent432 r (Start.inventory n (Start.code b I)) U
  rw [Start.issues U I hI,(Start.code_props b I hL.2).2.2]
/-- Native gauge invariance from the same fixed inventory and actual charge. -/
theorem actualPaperNativeFrozenPacketGauge432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n):
    GaugeInvariant (actualPaperNativeFrozenPacket432 c b β r I):=by
  intro k U
  simp only [actualPaperNativeFrozenPacket432,gauge_flags,actualPaperFrozenChargeGauge432 c b I k U,
    actualPaperNativeCutoffComponentGauge432 r I k U]
theorem actualPaperNativeFrozenPacketMove432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)(s:Signed)(x:Site n)(U:Config SU.group n):
    actualPaperNativeFrozenPacket432 c b β r (I.image (affine s x)) U=
      actualPaperNativeFrozenPacket432 c b β r I (pull s x U):=by
  unfold actualPaperNativeFrozenPacket432
  simp only [spark_transport,←Work.H03.flags_send s x b.threshold U,Finset.image_subset_image_iff (aff_inj ..),
    actualPaperFrozenChargeMove432,actualPaperNativeCutoffComponentMove432]
/-- Genuine finite protected flags test is Borel. This does not require
measurability of arbitrary actual native gauge witnesses. -/
theorem actualPaperNativeFrozenPacketMeas432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n):
    Measurable (actualPaperNativeFrozenPacket432 c b β r I):=by
  unfold actualPaperNativeFrozenPacket432
  by_cases hS:Spark (pad b) I
  · simp only [hS,true_and]
    have he:{U:Config SU.group n|I⊆flags b.threshold U}=
        ⋂x:{x:Site n//x∈I},{U:Config SU.group n|x.val∈flags b.threshold U}:=by
      ext U
      simp
      rfl
    refine Measurable.ite (he.symm ▸ MeasurableSet.iInter (fun x=>(flags_open x.val b.threshold).measurableSet)) ?_ measurable_const
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul (actualPaperFrozenChargeMeas432 c b I))).mul
      (actualPaperNativeCutoffComponentMeas432 r I)
  · simp [hS,measurable_const]

/-- The old admission equation, weaker than membership in the full global
component registry, suffices for the exact native pointwise K price. This
is the property available on every physical force clamp before summation. -/
theorem actualPaperNativeFrozenPacketAdmitted432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)
    (h:Decent c b)(U:Config SU.group n)(hS:Spark (pad b) I)
    (hF:region b I∩flags b.threshold U=I):
    actualPaperNativeFrozenPacket432 c b β r I U=
      (actualPaperSmoothStartupRaw432 n c b β r).K (Start.code b I) U:=by
  have hi:I⊆flags b.threshold U:=hF ▸ Finset.inter_subset_right
  have hc:=Start.code_props b I hS
  unfold actualPaperNativeFrozenPacket432
  rw [if_pos ⟨hS,hi⟩,actualPaperFrozenChargeEq432 c b I h U hF]
  change _=(Start.raw SU.group n c b β).K (Start.code b I) U*actualPaperNativeCutoffComponent432 r (Start.inventory n (Start.code b I)) U
  rw [hc.2.2]
  congr 1
  rw [Start.raw,Ovens.Pipes.pours,Start.payload]
  simp only [if_pos hc.1.1,Start.paid,Start.admission,hc.1.2,true_and]
  change Real.exp (-β*charge c b I U)=(if Start.extent n (Start.code b I)∩flags b.threshold U=Start.inventory n (Start.code b I)
      then Real.exp (-β*charge c b (Start.inventory n (Start.code b I)) U) else 0)
  rw [hc.2.1,hc.2.2,hF,if_pos rfl]

end
end Paper
#print axioms Paper.actualPaperNativeFrozenPacketLocal432
#print axioms Paper.actualPaperNativeFrozenPacketProtect432
#print axioms Paper.actualPaperNativeFrozenPacketEq432
#print axioms Paper.actualPaperNativeFrozenPacketGauge432
#print axioms Paper.actualPaperNativeFrozenPacketMove432

#print axioms Paper.actualPaperNativeFrozenPacketMeas432

#print axioms Paper.actualPaperNativeFrozenPacketAdmitted432
