import YM.CF.Scree.Brief
import ActualPaperWilsonStartupMixedLight432
import ActualPaperNativeScalarCook432
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped BigOperators Classical ContDiff Topology Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 2400000
variable {n:Side}
/-- Literal Taxi.Pius moldV without its heavy imports. This is an actual
native `Cipher n` rather than a surrogate scalar type. -/
def actualPaperNativeMold432(n:Side):ℝ→L[ℝ] Cipher n:=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1:Cipher n)
theorem actualPaperNativeMoldValue432(n:Side)(r:ℝ):
    actualPaperNativeMold432 n r=hollow (↑r):=by
  exact actualPaperNativeScalarMoldHollow432 (I:=Dwell n) r
/-- Exact PressB scalar activity constructor with no external orientation or
Prism callbacks. Only the actual scalar germ Signs is a hypothesis. -/
theorem actualPaperNativeScalarPressB432(P:BudgetPoint)(X:Hub n)
    (F:Pane n→ℝ)(h C:ℝ)(g:P.Regular X.val.2 F)
    (w:∀U:Pane n,pingS P.threshold X.val.2 U→
      Signs P X.val.1 ((Complex.ofRealCLM ∘ F) ∘ increment U) C):
    PressB P X (fun U=>actualPaperNativeMold432 n (F U)) h C:=by
  let L:=actualPaperNativeMold432 n
  have ht:0≤C:=(w 1 (ping_f P X.val.2)).grade
  refine ⟨fun i j p=>congrArg L (g.sites _ _ p),fun i=>?_,
    L.continuous.measurable.comp g.borel,fun i v'=>?_,fun i=>Neutral.rsmul _ Neutral.one,
    Pi.single ∅ C,fun i=>?_,fun i z j=>?_,?_⟩
  · change Flour _ (actualPaperNativeMold432 n (F i)).val
    rw [actualPaperNativeMoldValue432];exact actualPaperNativeHollowSupported432 _ _
  · change L (F _) = _
    rw [show F _=F i from g.symmetry v' i]
    change F i • (1:Cipher n)=paintR false false (tradew n v') (F i • 1)
    rw [map_smul,map_one]
  · rw [Pi.single_apply];split_ifs;exact ht;exact le_rfl
  · by_cases t:j=∅
    · subst j
      rw [Pi.single_eq_same]
      have he:(fun x:tangD n=>crumb (L (F (increment i x))).val ∅)=
        ((Complex.ofRealCLM ∘ F) ∘ increment i):=by
        funext x
        change Pastry.pane (actualPaperNativeMold432 n (F _))=_
        rw [actualPaperNativeMoldValue432,actualPaperNativeHollowPane432];rfl
      change Signs P X.val.1 (fun x:tangD n=>crumb (L (F (increment i x))).val ∅) C
      rw [he]
      exact w i z
    · rw [Pi.single_eq_of_ne t]
      have he:(fun x:tangD n=>crumb (L (F (increment i x))).val j)=fun _=> (0:ℂ):=by
        funext x
        unfold L
        rw [actualPaperNativeMoldValue432]
        exact actualPaperNativeHollowCrumb432 _ j t
      change Signs P X.val.1 (fun x:tangD n=>crumb (L (F (increment i x))).val j) 0
      rw [he]
      refine ⟨le_rfl,contDiffAt_const,fun j hj k hk=>?_⟩
      simp
  apply le_of_eq
  simp [Pi.single_apply,tariff,endL,mul_ite]
/-- Actual residual scalar Pressure activity with all mixed directional
jets, constants chosen before the physical period. `β` is real here;
complex coupling is assembled as the two charged scalar channels. -/
theorem actualPaperNativeResidualPressure432(k pwr:ℕ):
    ∃ C δ:ℝ,0<C∧0<δ∧δ≤1∧
    ∀b:BudgetPoint,b.order=k→b.power=pwr→b.threshold≤δ→
    ∀(n:Side)(p:Cell (More n))(o:Seat n)(ho:o∈touched p)(β h:ℝ),
      PressB b ⟨(o,touched p),ho⟩
        (fun U=>actualPaperNativeMold432 n (β*residual SU.group p U))
        h (‖β‖*C*b.threshold^5):=by
  obtain ⟨C,δ,hC,hδ,hδ1,hM⟩:=YM.WilsonStartup.NativeCore.actualPaperResidualMixedBudget432 SU.group k pwr
  refine ⟨C,δ,hC,hδ,hδ1,fun b hb hp hd n p o ho β h=>?_⟩
  apply actualPaperNativeScalarPressB432 b ⟨(o,touched p),ho⟩ _ h _
  · exact Start.times_reg β (residual_regular p b)
  intro U hU
  let f:=residual SU.group p ∘ increment U
  have hH:Healthy b.threshold (touched p) U:=ping_le hU
  have H:ContDiffAt ℝ (b.order:ℕ∞) f 0:=(residual_regular p b).smooth U hH
  let L:ℝ→L[ℝ] ℂ:=β • Complex.ofRealCLM
  have he:((Complex.ofRealCLM ∘ (fun U:Pane n=>β*residual SU.group p U)) ∘ increment U)=L ∘ f:=by
    funext x
    simp [L,f,Complex.ofRealCLM_apply,Complex.real_smul, mul_comm]
  rw [he]
  refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) hC.le) (pow_nonneg b.threshold_pos.le _),
    L.contDiff.contDiffAt.comp _ H,fun j hj w hw=>?_⟩
  have H':ContDiffAt ℝ j f 0:=H.of_le (Nat.cast_le.mpr hj)
  rw [L.iteratedFDeriv_comp_left H' le_rfl]
  change ‖β • (Complex.ofRealCLM (iteratedFDeriv ℝ j f 0 w))‖≤_
  rw [norm_smul,Complex.ofRealCLM_apply,Complex.norm_real]
  have hJ:j≤k:=by simpa [hb] using hj
  have hq:=hM b hb hp hd (More n) p o ho U hH j hJ w hw
  calc
    _≤‖β‖*(C*b.threshold^5):=mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    _=_:=by ring

/-- The actual physical `openG` ignores every stored edge read wholly
inside a force packet's 5B halo. Hence any LocalOn packet is constant in
all directions allowed by ForceB.costP (not just infinitesimally). -/
theorem actualPaperNativeForceOpenGConst432(P:BudgetPoint)(X:Force n)(U:Pane n)(a:tangD n)
    (h:X.val.1.val.2⊆halo (5*P.B) X.val.2):
    Agrees X.val.1.val.2 (increment U (openG P X.val.2 a)) U:=by
  intro e he hf
  have hd:¬Disjoint (ends e) (halo (5*P.B) X.val.2):=fun hh=>
    Finset.disjoint_left.mp hh (show e.1∈ends e from by simp) (h he)
  simp [increment,openG,hd]
/-- Actual native scalar ForceB constructor; true local raw support,
protected flags and known amplitude on the original strict clamp mask.
Higher germ derivatives vanish because `openG` really freezes the payload. -/
theorem actualPaperNativeScalarForceB432(P:BudgetPoint)(X:Force n)
    (F:Pane n→ℝ)(h C:ℝ)(hC:0≤C)
    (hlocal:LocalOn X.val.1.val.2 F)(hmeas:Measurable F)(hgauge:GaugeInvariant F)
    (hprotect:∀U,F U≠0→X.val.2⊆flags P.threshold U)
    (hreadzero:¬inspected X.val.2⊆X.val.1.val.2→∀U,F U=0)
    (hfreeze:∀(U:Pane n)(a:tangD n),F (increment U (openG P X.val.2 a))=F U)
    (hbound:∀U,pingS P.threshold (X.val.1.val.2\X.val.2) U→‖F U‖≤C):
    ForceB P X (fun U=>actualPaperNativeMold432 n (F U.1)) h C:=by
  let L:=actualPaperNativeMold432 n
  refine ⟨fun V W τ ν he _=>congrArg L (hlocal V W he),fun U=>?_,fun hn=>by funext U;change L (F U.1)=0;rw [hreadzero hn U.1,map_zero],
    L.continuous.measurable.comp (hmeas.comp measurable_fst),fun U hp=>?_,fun V τ g=>?_,
    fun U=>Neutral.rsmul _ Neutral.one,Pi.single ∅ C,fun i=>?_,fun U hU j=>?_,?_⟩
  · change Flour _ (actualPaperNativeMold432 n (F U.1)).val
    rw [actualPaperNativeMoldValue432];exact actualPaperNativeHollowSupported432 _ _
  · apply hprotect U.1
    intro hz;apply hp
    change L (F U.1)=0
    rw [hz,map_zero]
  · change L (F (Lattice.gauge g V))=paintR false false (tradew n g) (L (F V))
    rw [hgauge g V]
    change F V • (1:Cipher n)=paintR false false (tradew n g) (F V • 1)
    rw [map_smul,map_one]
  · rw [Pi.single_apply];split_ifs;exact hC;exact le_rfl
  · have he(a:tangD n):F (increment U.1 (openG P X.val.2 a))=F U.1:=
      hfreeze U.1 a
    by_cases hj:j=∅
    · subst j;rw [Pi.single_eq_same]
      have hf:(fun a:tangD n=>crumb (L (F (increment U.1 (openG P X.val.2 a)))).val ∅)=fun _=>(F U.1:ℂ):=by
        funext a
        rw [he]
        change Pastry.pane (actualPaperNativeMold432 n (F U.1))=_
        rw [actualPaperNativeMoldValue432,actualPaperNativeHollowPane432]
      change Signs P X.val.1.val.1 (fun a:tangD n=>crumb (L (F (increment U.1 (openG P X.val.2 a)))).val ∅) C
      rw [hf]
      refine ⟨hC,contDiffAt_const,fun k _ w _=>?_⟩
      by_cases hk:k=0
      · subst k;rw [iteratedFDeriv_zero_apply,Complex.norm_real];exact hbound _ hU
      · rw [iteratedFDeriv_const_of_ne hk];simpa using hC
    · rw [Pi.single_eq_of_ne hj]
      have hf:(fun a:tangD n=>crumb (L (F (increment U.1 (openG P X.val.2 a)))).val j)=fun _=>(0:ℂ):=by
        funext a
        unfold L
        rw [actualPaperNativeMoldValue432]
        exact actualPaperNativeHollowCrumb432 _ j hj
      change Signs P X.val.1.val.1 (fun a:tangD n=>crumb (L (F (increment U.1 (openG P X.val.2 a)))).val j) 0
      rw [hf]
      exact ⟨le_rfl,contDiffAt_const,fun _ _ _ _=>by simp⟩
  apply le_of_eq
  simp [Pi.single_apply,tariff,endL,mul_ite]

end
end Paper
#print axioms Paper.actualPaperNativeMoldValue432
#print axioms Paper.actualPaperNativeScalarPressB432

#print axioms Paper.actualPaperNativeResidualPressure432

#print axioms Paper.actualPaperNativeForceOpenGConst432
#print axioms Paper.actualPaperNativeScalarForceB432
