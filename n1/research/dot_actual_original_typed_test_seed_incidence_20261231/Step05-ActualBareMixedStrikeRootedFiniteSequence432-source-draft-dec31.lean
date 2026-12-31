import Step05ActualBareSingleMIDRootedFiniteSequence432
import Step05ActualBareTrueFactorSequenceRootDelta432

/-! Actual four-field same-MID mixed strike positive kernel. The
analytic mixed entry cap is supplied by the literal fixed-cap chain
rule (same physical histories); no smallness of measured gauges is
invented. Exact propagation/anchor and weighted root replay use the
original true SpinSite roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix YM.CF
open XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

def actualBareMixedStrikeOperator432
    (A:Paper.GaugeField N→Paper.FieldOp N)(V W:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g h:Paper.SU2):Paper.FieldOp N :=
  (A (actualNumericalSingleMIDReplace432 V e g)-A V)-
    (A (actualNumericalSingleMIDReplace432 W e h)-A W)

theorem actualBareMixedStrikeStrict432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V W:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g h:Paper.SU2):
    YM.CF.Lat.Strict (fun _:Paper.GaugeField N=>actualBareMixedStrikeOperator432 A V W e g h) rad:=by
  constructor
  · intro X p q hsep
    simp [actualBareMixedStrikeOperator432,Matrix.sub_apply,hStrict.stops _ _ _ hsep]
  · intro p q X Y hlocal
    rfl

def actualBareMixedStrikeKernel432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)
    (V W:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g h:Paper.SU2)
    (stride:ℕ)(a:ℝ):ActualBarePositiveKernel432 N:=
  fun i j=>actualBareHullWeight432 rad stride a*
    ‖actualBareEncoderSpinBlock432 (actualBareMixedStrikeOperator432 A V W e g h) i j‖

theorem actualBareMixedStrikeKernelBound432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V W:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g h:Paper.SU2)
    (C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,‖actualBareMixedStrikeOperator432 A V W e g h p q‖≤C)
    (stride:ℕ)(a:ℝ):
    actualBarePositiveKernelBound432
      (actualBareMixedStrikeKernel432 A rad V W e g h stride a)
      (actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C)):=by
  let F:=fun _:Paper.GaugeField N=>actualBareMixedStrikeOperator432 A V W e g h
  have hF:=actualBareMixedStrikeStrict432 A rad hStrict V W e g h
  have hw:0≤actualBareHullWeight432 rad stride a:=by
    unfold actualBareHullWeight432;positivity
  refine ⟨by positivity,fun i j=>by unfold actualBareMixedStrikeKernel432;positivity,?_,?_⟩
  · intro i
    unfold actualBareMixedStrikeKernel432
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (actualBareEncoderStrictBlockRow432 F rad hF V C hC hentry i) hw
  · intro j
    unfold actualBareMixedStrikeKernel432
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (actualBareEncoderStrictBlockCol432 F rad hF V C hC hentry j) hw

theorem actualBareMixedStrikeKernelSupport432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V W:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g h:Paper.SU2)
    (stride:ℕ)(a:ℝ)(i j:SpinSite N)
    (hi:i∉actualBareMIDStruckAnchorSet432 e rad)(hj:j∉actualBareMIDStruckAnchorSet432 e rad):
    actualBareMixedStrikeKernel432 A rad V W e g h stride a i j=0:=by
  have hzero (U:Paper.GaugeField N)(u:Paper.SU2):
      actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 U e u)) i j-
      actualBareEncoderSpinBlock432 (A U) i j=0:=by
    by_contra hn
    rcases actualBareEncoderSingleMIDStruckAnchor432 A rad hStrict U e u i j hn with ha|ha
    · exact hi (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
    · exact hj (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)
  have hmix:actualBareEncoderSpinBlock432
      (actualBareMixedStrikeOperator432 A V W e g h) i j=0:=by
    ext c d
    have hV:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℂ=>M c d) (hzero V g)
    have hW:=congrArg (fun M:Matrix (Fin 3) (Fin 3) ℂ=>M c d) (hzero W h)
    simp only [Matrix.sub_apply,Matrix.zero_apply,actualBareEncoderSpinBlock432] at hV hW
    simp [actualBareMixedStrikeOperator432,actualBareEncoderSpinBlock432,Matrix.sub_apply,hV,hW]
  unfold actualBareMixedStrikeKernel432
  rw [hmix,norm_zero,mul_zero]

theorem actualBareMixedStrikeRootedFiniteSequenceBound432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V W:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g h:Paper.SU2)
    (C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,‖actualBareMixedStrikeOperator432 A V W e g h p q‖≤C)
    (stride:ℕ)(a:ℝ)(l r:List (ActualBarePositiveKernel432 N×ℝ))
    (hl:∀p∈l,actualBarePositiveKernelBound432 p.1 p.2)
    (hr:∀p∈r,actualBarePositiveKernelBound432 p.1 p.2):
    let d:=actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C)
    actualBareStruckAllSequencePrice432 (actualBarePositiveRoute432 (l.map Prod.fst))
      (actualBareMixedStrikeKernel432 A rad V W e g h stride a)
      (actualBarePositiveRoute432 (r.map Prod.fst))≤
       8*((2*rad+5:ℕ):ℝ)^4*(l.map Prod.snd).prod*d*(r.map Prod.snd).prod:=by
  intro d
  have hP:=actualBarePositiveRouteBound432 l hl
  have hQ:=actualBarePositiveRouteBound432 r hr
  have hD:=actualBareMixedStrikeKernelBound432 A rad hStrict V W e g h C hC hentry stride a
  exact (actualBareStruckAllSequenceLeAnchor432 _ _ _ _ _ _
    hP hD hQ (actualBareMIDStruckAnchorSet432 e rad)
    (actualBareMixedStrikeKernelSupport432 A rad hStrict V W e g h stride a)).trans
    (actualBareStruckRootFiniteBound432 l r _ d hl hr hD e rad)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareMixedStrikeRootedFiniteSequenceBound432
