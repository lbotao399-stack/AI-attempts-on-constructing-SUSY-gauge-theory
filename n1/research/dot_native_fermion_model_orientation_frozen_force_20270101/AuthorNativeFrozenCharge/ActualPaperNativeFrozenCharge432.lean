import YM.Extra.WILSON_STARTUP.Packets
namespace Paper
open YM YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped BigOperators Classical Matrix.Norms.Frobenius
noncomputable section
set_option maxHeartbeats 700000
variable {G:Gauge}{n:Side}
/-- The exact signed due formula with only its good-face mask replaced
by the *registered packet inventory*. All face and kept-row reads remain
literal original native raw fields. -/
def actualPaperFrozenOwed432(c:Clip)(b:BudgetPoint)(I:Support n)(i:Key n)(U:Config G n):ℝ:=
    let u:=faceValue (i.frame U) i.root
    let r:=G.chord u
    let k:=Design.bulk c*‖G.curvature u‖^2/2
    if b.threshold<r then G.price u-c.linear*b.threshold*r
    else (if Disjoint i.skin I then k else Design.bulk c*G.price u)-
      (if PathData.kept c b.threshold 0 (i.frame U) then k else 0)
/-- Actual frozen due recovers the old due when the true flags agree on
its literal face support. No arbitrary minimizer or extension. -/
theorem actualPaperFrozenOwedEq432(c:Clip)(b:BudgetPoint)(I D:Support n)(i:Key n)(U:Config G n)
    (hi:i.skin⊆D)(hF:D∩flags b.threshold U=I):
    actualPaperFrozenOwed432 c b I i U=Key.owed c b i U:=by
  have he:Disjoint i.skin I ↔ Healthy b.threshold i.skin U:=by
    unfold Healthy
    rw [←hF]
    constructor
    · intro h
      exact Finset.disjoint_left.mpr fun x hx hy=>Finset.disjoint_left.mp h hx (Finset.mem_inter.mpr ⟨hi hx,hy⟩)
    · intro h
      exact Finset.disjoint_left.mpr fun x hx hy=>Finset.disjoint_left.mp h hx (Finset.mem_inter.mp hy).2
  unfold actualPaperFrozenOwed432 Key.owed due
  simp only [← Key.spins_healthy,show i.root.1=0 from rfl,he]
/-- Now the frozen charge is actually local before any flag equality: the
same kept reads and original physical signed face remain in radius B. -/
theorem actualPaperFrozenOwedLocal432(c:Clip)(b:BudgetPoint)(I:Support n)(i:Key n)(h:Decent c b):
    LocalOn (halo b.B {i.native}) (actualPaperFrozenOwed432 (G:=G) c b I i):=by
  intro U V he
  have ht:=Key.kept_reads c b i h U V he
  have hr:=i.readable U V he i.root (by simpa [Key.root] using h.radius)
  have hc(W:Config G n):=Face.send_price W i.root i.1 i.native G.chord G.chord_inv fun k g=>G.chord_conj g k
  have hp(W:Config G n):=Face.send_price W i.root i.1 i.native G.price G.price_inv fun k g=>G.price_conj g k
  have hk(W:Config G n):=Face.send_price W i.root i.1 i.native (fun w=>‖G.curvature w‖) (by simp) (fun k g=>by simp [Gauge.curvature_conjugate])
  simp only [decide_eq_decide,Key.frame] at ht
  unfold actualPaperFrozenOwed432
  simp only [Key.frame,hc,hp,hk,hr,ht]
/-- Actual frozen entire component, only within original radius B around
inventory. This is a real LocalOn function, safe as a physical ForceB. -/
def actualPaperFrozenCharge432(c:Clip)(b:BudgetPoint)(I:Support n)(U:Config G n):ℝ:=
    share*∑i:Key n,if i.native∈halo b.B I then actualPaperFrozenOwed432 c b I i U else 0
theorem actualPaperFrozenChargeLocal432(c:Clip)(b:BudgetPoint)(I:Support n)(h:Decent c b):
    LocalOn (region b I) (actualPaperFrozenCharge432 (G:=G) c b I):=by
  intro U V he
  unfold actualPaperFrozenCharge432
  refine congrArg (share*·) (Finset.sum_congr rfl (fun i _=>?_))
  split_ifs with hi
  · exact actualPaperFrozenOwedLocal432 c b I i h U V (agrees_mono he (region_test b hi))
  · rfl
theorem actualPaperFrozenChargeEq432(c:Clip)(b:BudgetPoint)(I:Support n)(h:Decent c b)(U:Config G n)
    (hF:region b I∩flags b.threshold U=I):
    actualPaperFrozenCharge432 c b I U=charge c b I U:=by
  unfold actualPaperFrozenCharge432 charge
  refine congrArg (share*·) (Finset.sum_congr rfl (fun i _=>?_))
  split_ifs with hi
  · apply actualPaperFrozenOwedEq432 c b I (region b I) i U _ hF
    exact (show i.skin⊆halo b.B {i.native} from fun z hz=>halo_spec.mpr
      ⟨i.native,Finset.mem_singleton_self _,(i.nearby hz).trans h.radius⟩).trans (region_test b hi)
  · rfl
/-- The complete actual flag test on inventory is already in its original
2B padded physical component (not its entire boundary flag test). -/
theorem actualPaperFrozenInventoryReads432(b:BudgetPoint)(hB:2≤b.B)(I:Support n):
    inspected I⊆region b I:=by
  intro z hz
  rw [inspected,Finset.mem_union] at hz
  rcases hz with hz|hz
  · exact subset_region b I hz
  · obtain ⟨p,_,hp⟩:=Finset.mem_biUnion.mp hz
    by_cases h:Disjoint I (touched p)
    · simp [h] at hp
    · rw [if_neg h] at hp
      obtain ⟨x,hx,hxp⟩:=Finset.not_disjoint_iff.mp h
      refine Finset.mem_biUnion.mpr ⟨x,hx,(mem_pad ..).mpr ?_⟩
      have hh:=separation_triangle x p.1 z
      rw [separation_comm p.1 z] at hh
      have hx0:=visit_near p hxp
      have hz0:=visit_near p hp
      omega
theorem actualPaperFrozenProtectLocal432(b:BudgetPoint)(hB:2≤b.B)(I:Support n):
    LocalOn (region b I) (fun U:Config G n=>decide (I⊆flags b.threshold U)):=by
  intro U V hUV
  have he:=flags_agree b.threshold U V I (agrees_mono hUV (actualPaperFrozenInventoryReads432 b hB I))
  apply decide_eq_decide.mpr
  rw [←Finset.inter_eq_left,←Finset.inter_eq_left,he]
/-- Gauge invariance of the frozen charge is an exact old signed formula,
not a gauge-averaged scalar. -/
theorem actualPaperFrozenOwedGauge432(c:Clip)(b:BudgetPoint)(I:Support n)(i:Key n):
    GaugeInvariant (actualPaperFrozenOwed432 (G:=G) c b I i):=by
  intro k U
  unfold actualPaperFrozenOwed432 Key.frame
  simp only [pulls_gauge,face_gauge,G.chord_conj,G.price_conj,PathData.kept,G.curvature_conjugate,G.norm_adjoint]
  congr!
theorem actualPaperFrozenChargeGauge432(c:Clip)(b:BudgetPoint)(I:Support n):
    GaugeInvariant (actualPaperFrozenCharge432 (G:=G) c b I):=by
  intro k U
  unfold actualPaperFrozenCharge432
  simp only [actualPaperFrozenOwedGauge432 c b I _ k U]
/-- Genuine signed/translated local scalar packet reentry. -/
theorem actualPaperFrozenOwedMove432(c:Clip)(b:BudgetPoint)(I:Support n)(i:Key n)(s:Signed)(x:Site n)(U:Config G n):
    actualPaperFrozenOwed432 c b (I.image (affine s x)) (Key.perm s x i) U=
      actualPaperFrozenOwed432 c b I i (pull s x U):=by
  unfold actualPaperFrozenOwed432
  simp only [Key.oriented,Key.spun,Finset.disjoint_image (aff_inj ..)]
  rfl
theorem actualPaperFrozenChargeMove432(c:Clip)(b:BudgetPoint)(I:Support n)(s:Signed)(x:Site n)(U:Config G n):
    actualPaperFrozenCharge432 c b (I.image (affine s x)) U=actualPaperFrozenCharge432 c b I (pull s x U):=by
  unfold actualPaperFrozenCharge432
  rw [←Equiv.sum_comp (Key.perm s x)]
  congr 1
  apply Finset.sum_congr rfl;intro i _
  simp only [show (Key.perm s x i).native=affine s x i.native from rfl,halo_image_mem,actualPaperFrozenOwedMove432]

/-- Frozen due remains measurable (the actual raw kept surface is Borel). -/
theorem actualPaperFrozenOwedMeas432(c:Clip)(b:BudgetPoint)(I:Support n)(i:Key n):
    Measurable (actualPaperFrozenOwed432 (G:=G) c b I i):=by
  let F:Config G n→G.El:=fun U=>faceValue (i.frame U) i.root
  have hF:Continuous F:=by
    unfold F Key.frame
    exact (show Continuous (fun U:Config G n=>faceValue U i.root) by unfold faceValue;fun_prop).comp (continuous_pull ..)
  unfold actualPaperFrozenOwed432
  refine Measurable.ite (isOpen_lt continuous_const (G.continuous_chord.comp hF)).measurableSet ?_ (Measurable.sub ?_ ?_)
  · exact (G.continuous_price.comp hF).measurable.sub (measurable_const.mul (G.continuous_chord.comp hF).measurable)
  · split_ifs
    · exact measurable_const.mul ((G.continuous_curvature.comp hF).norm.measurable.pow_const 2) |>.div_const _
    · exact measurable_const.mul (G.continuous_price.comp hF).measurable
  · exact Measurable.ite ((PathData.kept_closed c b.threshold (0:Site n)).preimage (continuous_pull ..)).measurableSet
      (measurable_const.mul ((G.continuous_curvature.comp hF).norm.measurable.pow_const 2) |>.div_const _) measurable_const
theorem actualPaperFrozenChargeMeas432(c:Clip)(b:BudgetPoint)(I:Support n):
    Measurable (actualPaperFrozenCharge432 (G:=G) c b I):=by
  unfold actualPaperFrozenCharge432
  refine Measurable.mul measurable_const (Finset.measurable_fun_sum _ fun i _=>?_)
  split_ifs
  · exact actualPaperFrozenOwedMeas432 c b I i
  · exact measurable_const

end
end Paper
#print axioms Paper.actualPaperFrozenOwedEq432
#print axioms Paper.actualPaperFrozenOwedLocal432
#print axioms Paper.actualPaperFrozenChargeLocal432
#print axioms Paper.actualPaperFrozenChargeEq432

#print axioms Paper.actualPaperFrozenInventoryReads432
#print axioms Paper.actualPaperFrozenProtectLocal432
#print axioms Paper.actualPaperFrozenChargeGauge432
#print axioms Paper.actualPaperFrozenChargeMove432

#print axioms Paper.actualPaperFrozenChargeMeas432
