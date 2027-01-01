import ActualPaperNativeForceRoster432
import ActualPaperNativeFrozenComplexPacket432
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators YM.WilsonStartup.Start
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Side}
/-- Literal strict physical ping predicate, copied verbatim from Scree.Brief.
Only the actual original-name alias is pending heavy Brief import. -/
def actualPaperNativeStrictGood432(t:ℝ)(D:Support n)(U:Config SU.group n):Prop:=
    ∀p:Cell n,¬Disjoint D (touched p)→SU.group.chord (faceValue U p)<t
theorem actualPaperNativeStrictGoodHealthy432(t:ℝ)(D:Support n)(U:Config SU.group n)
    (hEq:∀p:Cell n,SU.group.chord (faceValue U p)≠t):
    actualPaperNativeStrictGood432 t D U↔Healthy t D U:=by
  unfold actualPaperNativeStrictGood432 Healthy
  constructor
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hF
    obtain ⟨p,hp,hb⟩:=(flags_spec t U x).mp hF
    exact (not_lt_of_ge (h p (fun hd=>Finset.disjoint_left.mp hd hx hp)).le) hb
  · intro h p hp
    obtain ⟨x,hx,hxp⟩:=Finset.not_disjoint_iff.mp hp
    have hb:SU.group.chord (faceValue U p)≤t:=le_of_not_gt (fun hv=>
      Finset.disjoint_left.mp h hx ((flags_spec t U x).mpr ⟨p,hxp,hv⟩))
    exact lt_of_le_of_ne hb (hEq p)
/-- Physical rooted label payload. Every true original Foot is split over
all distinct points of its registered support, not arbitrary selected root. -/
def actualPaperNativeRootedForceValue432(c:Clip)(b:BudgetPoint)(β r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n):ℝ:=
  if Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2 then
    actualPaperNativeFrozenPacket432 c b β r i.val.2 U/(i.val.1.val.2).card else 0
def actualPaperNativeRootedClamp432(c:Clip)(b:BudgetPoint)(β r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n):ℝ:=
  if actualPaperNativeStrictGood432 b.threshold (i.val.1.val.2\i.val.2) U then
    actualPaperNativeRootedForceValue432 c b β r i U else 0
/-- Literal scalar counterpart of physical Scree.fueled (finite labels, same
exact cover and pairwise disjoint footprints, then actual strict clamp). -/
def actualPaperNativeRootedFueled432(c:Clip)(b:BudgetPoint)(β r:ℝ)(U:Config SU.group n):ℝ:=
  ∑S:Finset (ActualNativeStartupForce432 n),
    if S.biUnion (fun i=>i.val.2)=flags b.threshold U∧
      Set.PairwiseDisjoint (S:Set (ActualNativeStartupForce432 n)) (fun i=>i.val.1.val.2) then
      ∏i∈S,actualPaperNativeRootedClamp432 c b β r i U else 0
/-- On a genuine native component, the physical clamp is open away from
its true inventory; the zero-measure threshold equality was handled
separately. Its exact weight is old smooth K divided by root multiplicity. -/
theorem actualPaperNativeRootedClampLift432(c:Clip)(b:BudgetPoint)(β r:ℝ)
    (h:Decent c b)(U:Config SU.group n)(hEq:∀p:Cell n,SU.group.chord (faceValue U p)≠b.threshold)
    (I:ActualNativePacketRoster432 b (flags b.threshold U))(x:ActualNativePacketRoots432 b (flags b.threshold U) I):
    actualPaperNativeRootedClamp432 c b β r (actualPaperNativeForceLift432 b (flags b.threshold U) ⟨I,x⟩) U=
      (actualPaperSmoothStartupRaw432 n c b β r).K (Start.code b I.val) U/Fintype.card (ActualNativePacketRoots432 b (flags b.threshold U) I):=by
  have hF:=coverage b _ I.property
  have hG:Healthy b.threshold (region b I.val\I.val) U:=by
    unfold Healthy
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hi:y∈I.val:=by rw [←hF];exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1,hz⟩
    exact (Finset.mem_sdiff.mp hy).2 hi
  have hS:= (actualPaperNativeStrictGoodHealthy432 b.threshold _ U hEq).2 hG
  have hSpark:Spark (pad b) I.val:=(Ac.lives (pad b) _ I.property).2
  unfold actualPaperNativeRootedClamp432 actualPaperNativeRootedForceValue432 actualPaperNativeForceLift432
  dsimp only
  rw [if_pos hS,if_pos ⟨hSpark,rfl⟩,actualPaperNativeFrozenPacketEq432 c b β r I.val h U I.property,Fintype.card_coe]
/-- The full physical finite rooted force sum equals the original scalar
smooth startup gas exactly (under the same true native non-boundary input).
All roots counted, no missing or duplicate component factor. -/
theorem actualPaperNativeRootedFueledEq432(c:Clip)(b:BudgetPoint)(β r:ℝ)(h:Decent c b)
    (hB:1≤b.B)(hr:0<r)(ht:b.threshold^2≤r^2/2)(U:Config SU.group n)
    (hEq:∀p:Cell n,SU.group.chord (faceValue U p)≠b.threshold):
    actualPaperNativeRootedFueled432 c b β r U=(actualPaperSmoothStartupRaw432 n c b β r).gas b U:=by
  let D:=flags b.threshold U
  let R:=ActualNativePacketRoots432 b D
  let lift:=actualPaperNativeForceLift432 b D
  let w:=fun i=>actualPaperNativeRootedClamp432 c b β r i U
  let K:=fun I:ActualNativePacketRoster432 b D=>(actualPaperSmoothStartupRaw432 n c b β r).K (Start.code b I.val) U
  have he:actualPaperNativeRootedFueled432 c b β r U=
      ∑S:Finset (ActualNativeStartupForce432 n),if S∈Finset.univ.image (ActualOldRootedPacketProducts.labels R lift) then ∏i∈S,w i else 0:=by
    unfold actualPaperNativeRootedFueled432
    apply Finset.sum_congr rfl
    intro S _
    by_cases hR:actualPaperNativeForceRosterOK432 b D S
    · rw [if_pos ⟨hR.1,hR.2.1⟩,if_pos ((actualPaperNativeForceRosterEquiv432 b D S).mp hR)]
    · rw [if_neg (fun hp=>hR ((actualPaperNativeForceRosterEquiv432 b D S).mpr hp))]
      split_ifs with hC
      · have hex:∃i∈S,¬(Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2):=by
          by_contra! hh
          exact hR ⟨hC.1,hC.2,hh⟩
        obtain ⟨i,hi,hn⟩:=hex
        have hz:w i=0:=by
          unfold w actualPaperNativeRootedClamp432 actualPaperNativeRootedForceValue432
          simp [hn]
        exact Finset.prod_eq_zero hi hz
      · rfl
  rw [he,ActualOldRootedPacketProducts.uniform_root_product R lift (actualPaperNativeForceLiftInj432 b D) w K]
  · rw [actualPaperSmoothStartupGas432 c b hB β r hr ht U,Start.gas_raw h]
    change (∏I:ActualNativePacketRoster432 b D,K I)=_
    have hK(I:ActualNativePacketRoster432 b D):K I=Real.exp (-β*charge c b I.val U)*actualPaperNativeCutoffComponent432 r I.val U:=by
      unfold K actualPaperSmoothStartupRaw432
      dsimp only
      rw [Start.issues U I.val I.property,(Start.code_props b I.val (Ac.lives (pad b) D I.property).2).2.2]
    simp_rw [hK]
    rw [Finset.prod_mul_distrib]
    have hsum:(∑I:ActualNativePacketRoster432 b D,charge c b I.val U)=share*∑i:Key n,Key.owed c b i U:=by
      calc
        _=∑I∈parts b D,charge c b I U:=Finset.sum_coe_sort (parts b D) (fun I=>charge c b I U)
        _=_:=charge_sum c b h U
    rw [←Real.exp_sum,←Finset.mul_sum,hsum]
    rw [actualPaperNativeCutoffOriginalComponents432 b hB r hr ht U]
    congr 1
    exact Finset.prod_coe_sort (parts b D) (fun I=>actualPaperNativeCutoffComponent432 r I U)
  · intro I x
    exact actualPaperNativeRootedClampLift432 c b β r h U hEq I x
/-- Exact complex rooted force coefficient at arbitrary actual coupling.
Its real part and imaginary part are the physical Corr scalar arrays. -/
def actualPaperNativeRootedForceComplex432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n):ℂ:=
  if Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2 then
    actualPaperNativeFrozenComplexPacket432 c b z r i.val.2 U/(i.val.1.val.2).card else 0
theorem actualPaperNativeRootedComplexNorm432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n):
    ‖actualPaperNativeRootedForceComplex432 c b z r i U‖=actualPaperNativeRootedForceValue432 c b z.re r i U:=by
  unfold actualPaperNativeRootedForceComplex432 actualPaperNativeRootedForceValue432
  split_ifs
  · rw [norm_div,Complex.norm_natCast,actualPaperNativeFrozenComplexNorm432]
  · simp
/-- Exact actual strict clamp implies the old weak good condition, even
at a threshold equality elsewhere. No null set assumption in ForceB cap. -/
theorem actualPaperNativeStrictGoodToHealthy432(t:ℝ)(D:Support n)(U:Config SU.group n)
    (h:actualPaperNativeStrictGood432 t D U):Healthy t D U:=by
  unfold Healthy
  apply Finset.disjoint_left.mpr
  intro x hx hF
  obtain ⟨p,hp,hb⟩:=(flags_spec t U x).mp hF
  exact (not_lt_of_ge (h p (fun hd=>Finset.disjoint_left.mp hd hx hp)).le) hb
/-- Native actual pointwise rooted complex cap on every physical strict
clamp, with exact old forced-money price and actual root multiplicity.
No global component registry hypothesis is used. -/
theorem actualPaperNativeRootedComplexCap432(c:Clip)(b:BudgetPoint)(z:ℂ)(r l σ κ γ:ℝ)
    (hc:Decent c b)(hL:Start.Loan b l σ κ γ)(hz:l≤z.re)(i:ActualNativeStartupForce432 n)(U:Config SU.group n)
    (hU:actualPaperNativeStrictGood432 b.threshold (i.val.1.val.2\i.val.2) U):
    ‖actualPaperNativeRootedForceComplex432 c b z r i U‖≤actualPaperNativeForcePay432 b σ i:=by
  rw [actualPaperNativeRootedComplexNorm432]
  let I:=i.val.2
  let D:=i.val.1.val.2
  have hcard:0<(D.card:ℝ):=by exact_mod_cast (Finset.card_pos.mpr ⟨i.val.1.val.1,i.val.1.property⟩)
  unfold actualPaperNativeRootedForceValue432 actualPaperNativeForcePay432
  change (if Spark (pad b) I∧D=region b I then _ else 0)≤Start.offer b σ ⟨(D,I),i.property⟩/D.card
  by_cases hS:Spark (pad b) I∧D=region b I
  · rw [if_pos hS]
    apply div_le_div_of_nonneg_right _ hcard.le
    by_cases hi:I⊆flags b.threshold U
    · have hG:Healthy b.threshold (D\I) U:=actualPaperNativeStrictGoodToHealthy432 _ _ U hU
      have hF:D∩flags b.threshold U=I:=by
        ext x
        constructor
        · intro hx
          by_contra hn
          obtain ⟨hxD,hxF⟩:=Finset.mem_inter.mp hx
          exact Finset.disjoint_left.mp hG (Finset.mem_sdiff.mpr ⟨hxD,hn⟩) hxF
        · intro hx;exact Finset.mem_inter.mpr ⟨i.property.2 hx,hi hx⟩
      rw [actualPaperNativeFrozenPacketAdmitted432 c b z.re r I hc U hS.1 (by rwa [←hS.2])]
      have hcode:=Start.code_props b I hS.1
      have hFoot:Padded.name (Start.Foot n) (Start.code b I)=⟨(D,I),i.property⟩:=by
        apply Subtype.ext
        exact Prod.ext (hcode.2.1.trans hS.2.symm) hcode.2.2
      have hK:‖(actualPaperSmoothStartupRaw432 n c b z.re r).K (Start.code b I) U‖≤Start.cash n b σ (Start.code b I):=by
        have h0:=Start.forced_money hc hL.forced hL.slope hL.allows hz (Start.code b I) U
        change ‖(Start.raw SU.group n c b z.re).K (Start.code b I) U*actualPaperNativeCutoffComponent432 r (Start.inventory n (Start.code b I)) U‖≤_
        rw [hcode.2.2,norm_mul,Real.norm_of_nonneg (actualPaperNativeCutoffComponentRange432 r I U).1]
        refine (mul_le_of_le_one_right (norm_nonneg _) (actualPaperNativeCutoffComponentRange432 r I U).2).trans ?_
        exact h0.trans (mul_le_of_le_one_left (Start.cash_pos _) (Real.exp_le_one_iff.mpr (by linarith only [hL.forced])))
      apply (le_abs_self _).trans
      refine hK.trans_eq ?_
      unfold Start.cash
      rw [if_pos hcode.1.1,hFoot]
    · rw [show actualPaperNativeFrozenPacket432 c b z.re r I U=0 by simp [actualPaperNativeFrozenPacket432,hi]]
      unfold Start.offer
      split_ifs <;> positivity
  · rw [if_neg hS]
    apply div_nonneg _ hcard.le
    unfold Start.offer
    split_ifs <;> positivity

end
end Paper
#print axioms Paper.actualPaperNativeStrictGoodHealthy432
#print axioms Paper.actualPaperNativeRootedClampLift432
#print axioms Paper.actualPaperNativeRootedFueledEq432

#print axioms Paper.actualPaperNativeRootedComplexNorm432
#print axioms Paper.actualPaperNativeRootedComplexCap432
