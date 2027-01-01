import ActualPaperWilsonSmoothGas432
import YM.Extra.WILSON_STARTUP.Cake
namespace Paper
open YM YM.CF YM.Wilson YM.WilsonStartup YM.Lattice YM.RG YM.Ac YM.Ovens YM.Ovens.Pipes Shoot
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 700000
variable {n:Side}
/-- The literal native startup tap, with only forced amplitude multiplied
by the original face cutoff factor. Logarithmic attachments unchanged. -/
def actualPaperSmoothStartupTap432(n:Side)(c:Clip)(b:BudgetPoint)(r β:ℝ):Tap SU.group n:=
  let d:=Start.payload c b SU.group n β
  {d with forced:=fun i U=>d.forced i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U}
theorem actualPaperSmoothStartupTapRaw432(c:Clip)(b:BudgetPoint)(r β:ℝ):
    (Start.dictionary SU.group n).pours (actualPaperSmoothStartupTap432 n c b r β)=
      actualPaperSmoothStartupRaw432 n c b β r:=rfl
/-- Exact native upstream Digests at identical old budgets, no logarithm
of possibly vanishing c_r. -/
theorem actualPaperSmoothStartupDigests432(c:Clip)(b:BudgetPoint)(r β δ w:ℝ)
    (hc:Decent c b)(h:(Start.dictionary SU.group n).Digests (Start.payload c b SU.group n β) b δ w):
    (Start.dictionary SU.group n).Digests (actualPaperSmoothStartupTap432 n c b r β) b δ w:=by
  refine ⟨?_,h.visits,h.pays,h.steady,h.looks,h.reads,h.carries⟩
  rw [actualPaperSmoothStartupTapRaw432]
  exact actualPaperSmoothStartupValid432 c b β r δ w hc h.stamp
/-- Every native old local reach bound survives a fixed cutoff factor. -/
theorem actualPaperSmoothStartupReachBound432(c:Clip)(b:BudgetPoint)(r β:ℝ)(i:Label)(U:Config SU.group n):
    |reach (actualPaperSmoothStartupTap432 n c b r β) i U|≤|reach (Start.payload c b SU.group n β) i U|:=by
  cases i with
  | inl i=>
    change |(Start.payload c b SU.group n β).forced i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U|≤_
    rw [abs_mul,abs_of_nonneg (actualPaperNativeCutoffComponentRange432 r _ U).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (actualPaperNativeCutoffComponentRange432 r _ U).2
  | inr i=>rfl
/-- Old Buys charge and all-band Little witness unchanged, not a recreated
or weakened hard-core estimate. -/
theorem actualPaperSmoothStartupBuys432(c:Clip)(b:BudgetPoint)(r β κ γ:ℝ)
    (h:(Start.dictionary SU.group n).Buys (Start.payload c b SU.group n β) b κ γ):
    (Start.dictionary SU.group n).Buys (actualPaperSmoothStartupTap432 n c b r β) b κ γ:=by
  obtain ⟨f,hf,hr,hh⟩:=h.certificate
  exact ⟨h.margin,⟨f,hf,fun i U=>(actualPaperSmoothStartupReachBound432 c b r β i U).trans (hr i U),hh⟩⟩
theorem actualPaperSmoothStartupLittle432(c:Clip)(b:BudgetPoint)(r:ℝ)(X:Set ℝ)
    (h:(Start.dictionary SU.group n).little b (Start.payload c b SU.group n) X):
    (Start.dictionary SU.group n).little b (actualPaperSmoothStartupTap432 n c b r) X:=by
  obtain ⟨κ,γ,f,hM,hγ,hκ,hf,hr,hh⟩:=h
  exact ⟨κ,γ,f,hM,hγ,hκ,hf,fun a ha i U=>(actualPaperSmoothStartupReachBound432 c b r a i U).trans (hr a ha i U),hh⟩
/-- Two coupling values at the same cutoff; pointwise reach difference
cannot increase, because the smooth cutoff is fixed independently of β. -/
theorem actualPaperSmoothStartupReachDiff432(c:Clip)(b:BudgetPoint)(r a β:ℝ)(i:Label)(U:Config SU.group n):
    |reach (actualPaperSmoothStartupTap432 n c b r a) i U-reach (actualPaperSmoothStartupTap432 n c b r β) i U|≤
    |reach (Start.payload c b SU.group n a) i U-reach (Start.payload c b SU.group n β) i U|:=by
  cases i with
  | inl i=>
    change |(Start.payload c b SU.group n a).forced i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U-
      (Start.payload c b SU.group n β).forced i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U|≤_
    rw [←sub_mul,abs_mul,abs_of_nonneg (actualPaperNativeCutoffComponentRange432 r _ U).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (actualPaperNativeCutoffComponentRange432 r _ U).2
  | inr i=>rfl
theorem actualPaperSmoothStartupJet432(c:Clip)(b:BudgetPoint)(r:ℝ)(X:Set ℝ)
    (h:invariantJet b (Start.payload c b SU.group n) X):
    invariantJet b (actualPaperSmoothStartupTap432 n c b r) X:=by
  intro a ha i ε hε
  filter_upwards [h a ha i ε hε] with β hβ U
  exact (actualPaperSmoothStartupReachDiff432 c b r β a i U).trans (hβ U)
/-- The literal native continuum β curve and actual same support budgets,
only the old K difference multiplied by the fixed scalar factor. -/
theorem actualPaperSmoothStartupCurve432(c:Clip)(b:BudgetPoint)(r:ℝ)(X:Set ℝ)
    (h:Curve b (Bid.Cake (Start.payload c b SU.group n) (Start.dictionary SU.group n) (Design.top SU.group c) c b) X):
    Curve b (Bid.Cake (actualPaperSmoothStartupTap432 n c b r) (Start.dictionary SU.group n) (Design.top SU.group c) c b) X:=by
  refine ⟨h.beta,h.v,h.reg,h.forced,fun ε hε a ha=>?_⟩
  filter_upwards [h.continuous ε hε a ha] with y hy
  obtain ⟨u,v,hu,hv,hr,hf⟩:=hy
  refine ⟨u,v,hu,fun i=>⟨(hv i).1,fun U=>?_⟩,hr,hf⟩
  change ‖(Start.payload c b SU.group n a).forced i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U-
    (Start.payload c b SU.group n y).forced i U*actualPaperNativeCutoffComponent432 r (Start.inventory n i) U‖≤v i
  rw [←sub_mul,norm_mul,Real.norm_of_nonneg (actualPaperNativeCutoffComponentRange432 r _ U).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (actualPaperNativeCutoffComponentRange432 r _ U).2).trans ((hv i).2 U)
/-- Actual native whole bare startup cake exactly pure Wilson × fixed
smooth cutoff. This is scalar gauge only, not the target fermion source. -/
theorem actualPaperSmoothStartupCake432(c:Clip)(b:BudgetPoint)(r β:ℝ)(hB:1≤b.B)(hr:0<r)
    (ht:b.threshold^2≤r^2/2)(hc:Decent c b)(U:Config SU.group n):
    (Bid.Cake (actualPaperSmoothStartupTap432 n c b r) (Start.dictionary SU.group n) (Design.top SU.group c) c b β).eval U=
      bare β U*∏p:Cell n,actualPaperNativeFaceCutoff432 r U p:=by
  unfold Bid.Cake Rep.eval
  simp only [actualPaperSmoothStartupTapRaw432]
  rw [actualPaperSmoothStartupGas432 c b hB β r hr ht U,←mul_assoc]
  rw [←Start.evaluates hc U]
  rfl
end
end Paper
#print axioms Paper.actualPaperSmoothStartupDigests432
#print axioms Paper.actualPaperSmoothStartupBuys432
#print axioms Paper.actualPaperSmoothStartupLittle432
#print axioms Paper.actualPaperSmoothStartupJet432
#print axioms Paper.actualPaperSmoothStartupCurve432
#print axioms Paper.actualPaperSmoothStartupCake432
