import ActualPaperCutoffOriginalSmoothComponents432
import YM.Extra.WILSON_STARTUP.Gas
namespace Paper
open YM YM.CF YM.Wilson YM.WilsonStartup YM.Lattice YM.RG YM.Ac
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}
/-- Modify only the original forced component multiplier. Same regular
activity, exact original forced addresses and eligibility. -/
def actualPaperSmoothStartupRaw432(n:Side)(c:Clip)(b:BudgetPoint)(β r:ℝ):Activities SU.group n:=
    let A:=Start.raw SU.group n c b β
    {A with K:=fun i U=>A.K i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U}
/-- At the level of the literal native startup gas, a cutoff is exact and
absorbed locally without increasing any original KBound. -/
theorem actualPaperSmoothStartupGas432(c:Clip)(b:BudgetPoint)(hB:1≤b.B)(β r:ℝ)
    (hr:0<r)(ht:b.threshold^2≤r^2/2)(U:Config SU.group n):
    (actualPaperSmoothStartupRaw432 n c b β r).gas b U=
      (Start.raw SU.group n c b β).gas b U * ∏p:Cell n,actualPaperNativeFaceCutoff432 r U p:=by
  let A:=Start.raw SU.group n c b β
  let A':=actualPaperSmoothStartupRaw432 n c b β r
  let D:=flags b.threshold U
  let reg:=Start.registry b D
  have ha(s:Finset ℕ):A'.admissible b U s=A.admissible b U s:=rfl
  have hnonzero(i:ℕ)(h:A'.K i U≠0):A.K i U≠0:=by
    intro hz;apply h; change A.K i U*_=0;rw [hz,zero_mul]
  have hz(s:Finset ℕ)(hs:s≠reg):A'.gasOccurrence b s U=0:=by
    unfold Activities.gasOccurrence
    rw [ha]
    split_ifs with h
    · by_contra hn
      apply hs
      apply Start.active_reconstruct h.1 h.2
      intro i hi
      exact Start.admitted_actual (hnonzero i ((Finset.prod_ne_zero_iff.mp hn) i hi))
    · rfl
  have hz'(s:Finset ℕ)(hs:s≠reg):A.gasOccurrence b s U=0:=by
    unfold Activities.gasOccurrence
    split_ifs with h
    · by_contra hn
      apply hs
      exact Start.active_reconstruct h.1 h.2 (fun i hi=>Start.admitted_actual ((Finset.prod_ne_zero_iff.mp hn) i hi))
    · rfl
  have hreg:A.admissible b U reg:=Start.registered b D
  change A'.gas b U=A.gas b U*_
  unfold Activities.gas
  rw [tsum_eq_single reg hz,tsum_eq_single reg hz']
  unfold Activities.gasOccurrence
  rw [ha,if_pos hreg,if_pos hreg]
  change (∏i∈reg,A.K i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U)=_
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [actualPaperNativeCutoffOriginalComponents432 b hB r hr ht U]
  unfold reg Start.registry
  rw [Finset.prod_image (Start.code_inj (s:=parts b D) (fun i hi=>(Ac.lives _ D hi).2))]
  apply Finset.prod_congr rfl
  intro p hp
  rw [(Start.code_props b p (Ac.lives _ D hp).2).2.2]
/-- Every old absolute forcing budget is valid for the cutoff-modified exact
activities with the identical witnesses. No positivity or logarithm of c. -/
theorem actualPaperSmoothStartupKBound432(c:Clip)(b:BudgetPoint)(β r w:ℝ)
    (h:(Start.raw SU.group n c b β).KBound b w):
    (actualPaperSmoothStartupRaw432 n c b β r).KBound b w:=by
  obtain ⟨v,hv,hroot⟩:=h
  refine ⟨v,fun i=>⟨(hv i).1,fun U=>?_⟩,hroot⟩
  change ‖(Start.raw SU.group n c b β).K i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U‖≤v i
  rw [norm_mul,Real.norm_of_nonneg (actualPaperNativeCutoffComponentRange432 r _ U).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (actualPaperNativeCutoffComponentRange432 r _ U).2).trans ((hv i).2 U)
/-- Native trace cutoff on each face is exactly a smooth function of its
squared chord. Hence actual gauge and signed face transport follow. -/
theorem actualPaperNativeFaceCutoffChord432(r:ℝ)(U:Config SU.group n)(p:Cell n):
    actualPaperNativeFaceCutoff432 r U p=
      actualPaperSmoothRadiusK432 r (2-SU.group.chord (faceValue U p)^2):=by
  unfold actualPaperNativeFaceCutoff432 actualPaperSmoothRadiusCutoff432
  rw [actualPortSU2MatrixValue432]
  congr 1
  linarith [actualPaperSmoothNativeTrace432 (faceValue U p)]
theorem actualPaperNativeCutoffComponentGauge432(r:ℝ)(q:Support n):
    GaugeInvariant (actualPaperNativeCutoffComponent432 (n:=n) r q):=by
  intro k U
  unfold actualPaperNativeCutoffComponent432
  apply Finset.prod_congr rfl;intro p _
  split_ifs
  · rw [actualPaperNativeFaceCutoffChord432,actualPaperNativeFaceCutoffChord432,face_gauge,SU.group.chord_conj]
  · rfl
theorem actualPaperNativeCutoffComponentMeas432(r:ℝ)(q:Support n):
    Measurable (actualPaperNativeCutoffComponent432 (n:=n) r q):=by
  unfold actualPaperNativeCutoffComponent432
  apply Continuous.measurable
  apply continuous_finset_prod
  intro p _
  by_cases hp:touched p⊆q
  · simp only [hp,if_true]
    simp_rw [actualPaperNativeFaceCutoffChord432]
    have hf:Continuous (fun U:Config SU.group n=>faceValue U p):=by unfold faceValue;fun_prop
    exact (actualPaperSmoothRadiusDiff432 r).continuous.comp (continuous_const.sub ((SU.group.continuous_chord.comp hf).pow 2))
  · simp only [hp,if_false];exact continuous_const
/-- Same original forced eligibility and Borel/read laws. True cutoff
factor uses only inventory, which is a subset of old forced support. -/
theorem actualPaperSmoothStartupForcedFamily432(c:Clip)(b:BudgetPoint)(β r:ℝ)
    (h:Decent c b):
    (actualPaperSmoothStartupRaw432 n c b β r).ForcedFamily b:=by
  let A:=Start.raw SU.group n c b β
  have hA:A.ForcedFamily b:=Start.forcedFamily h β
  have hi(i:ℕ):Start.inventory n i=(A.forced i).inventory:=rfl
  refine ⟨fun i k U=>?_,hA.symtest,fun i=>?_,hA.meas_test,fun i U V hUV hflags=>?_,hA.reads_test,fun i U hK=>?_⟩
  · change A.K i (gauge k U)*actualPaperNativeCutoffComponent432 r (Start.inventory n i) (gauge k U)=_
    rw [hA.sym i k U,actualPaperNativeCutoffComponentGauge432 r _ k U]
    rfl
  · exact (hA.meas i).mul (actualPaperNativeCutoffComponentMeas432 r _)
  · change A.K i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U=A.K i V*actualPaperNativeCutoffComponent432 r (Start.inventory n i) V
    rw [hA.reads i U V hUV hflags]
    congr 1
    apply actualPaperNativeCutoffComponentLocal432
    apply agrees_mono hUV
    rw [hi i]
    exact (A.forced i).inventory_sup
  · apply hA.permit i U
    intro hz;apply hK
    change A.K i U*_=0
    rw [hz,zero_mul]

/-- Signed/translated component transport uses literal Face.send and same
four-corner footprint, not a post hoc replacement of the label set. -/
theorem actualPaperNativeCutoffComponentMove432(r:ℝ)(q:Support n)(s:Signed)(x:Site n)(U:Config SU.group n):
    actualPaperNativeCutoffComponent432 r (q.image (affine s x)) U=
      actualPaperNativeCutoffComponent432 r q (pull s x U):=by
  let e:Cell n≃Cell n:=Equiv.ofBijective (Face.send s x)
    ⟨Face.injective_send s x,Finite.injective_iff_surjective.mp (Face.injective_send s x)⟩
  unfold actualPaperNativeCutoffComponent432
  rw [←Equiv.prod_comp e]
  apply Finset.prod_congr rfl;intro p _
  change (if touched (Face.send s x p)⊆q.image (affine s x) then actualPaperNativeFaceCutoff432 r U (Face.send s x p) else 1)=_
  simp only [Work.H03.touched_send,Finset.image_subset_image_iff (aff_inj s x)]
  split_ifs
  · rw [actualPaperNativeFaceCutoffChord432,actualPaperNativeFaceCutoffChord432]
    rw [Face.send_price U p s x SU.group.chord SU.group.chord_inv (fun k g=>SU.group.chord_conj g k)]
  · rfl
theorem actualPaperSmoothStartupMoves432(c:Clip)(b:BudgetPoint)(β r:ℝ)(s:Signed)(x:Site n):
    Nonempty ((actualPaperSmoothStartupRaw432 n c b β r).Moves s x):=by
  let A:=Start.raw SU.group n c b β
  obtain ⟨M⟩:Nonempty (A.Moves s x):=Start.moves (c:=c) (b:=b) s x β
  refine ⟨⟨M.ep,M.kp,M.reg_site,M.reg_support,M.forced_support,M.forced_inventory,M.forced_tests,M.valuesE,fun i U=>?_⟩⟩
  change A.K (M.kp i) U*actualPaperNativeCutoffComponent432 r (Start.inventory n (M.kp i)) U=
      A.K i (pull s x U)*actualPaperNativeCutoffComponent432 r (Start.inventory n i) (pull s x U)
  rw [M.valuesK]
  congr 1
  have hi(j:ℕ):Start.inventory n j=(A.forced j).inventory:=rfl
  rw [hi (M.kp i),M.forced_inventory,←hi i]
  exact actualPaperNativeCutoffComponentMove432 _ _ _ _ _
/-- Complete native startup validity at the same old regular and forcing
budgets. This only modifies scalar physical gauge activity (not Fock). -/
theorem actualPaperSmoothStartupValid432(c:Clip)(b:BudgetPoint)(β r δ w:ℝ)
    (hc:Decent c b)(h:(Start.raw SU.group n c b β).Valid b δ w):
    (actualPaperSmoothStartupRaw432 n c b β r).Valid b δ w:=
  ⟨⟨h.regular.smooth,h.regular.at_flat,h.regular.vanish⟩,actualPaperSmoothStartupForcedFamily432 c b β r hc,
    fun s x=>actualPaperSmoothStartupMoves432 c b β r s x,h.boundE,
    actualPaperSmoothStartupKBound432 c b β r w h.boundK⟩

end
end Paper
#print axioms Paper.actualPaperSmoothStartupGas432
#print axioms Paper.actualPaperSmoothStartupKBound432

#print axioms Paper.actualPaperNativeFaceCutoffChord432
#print axioms Paper.actualPaperNativeCutoffComponentGauge432
#print axioms Paper.actualPaperNativeCutoffComponentMeas432
#print axioms Paper.actualPaperSmoothStartupForcedFamily432

#print axioms Paper.actualPaperNativeCutoffComponentMove432
#print axioms Paper.actualPaperSmoothStartupMoves432
#print axioms Paper.actualPaperSmoothStartupValid432
