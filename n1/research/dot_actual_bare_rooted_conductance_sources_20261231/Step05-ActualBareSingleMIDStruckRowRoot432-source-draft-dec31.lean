import Step05ActualBareSingleMIDStruckBlockDelta432
import Mathlib.Tactic

/-! One actual struck MID factor has complete finite propagation,
local read root hit, and true full color row/column δ budget.
These are the exact local primitives used by rooted prefix/suffix
conductance series. Numerical substitution only, original physical
region labels unchanged. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeFaceSelectorBall851
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

private theorem actualBareStrictNumericalDelta432 (A:Paper.GaugeField N→Paper.FieldOp N)
    (rad:ℕ)(hA:YM.CF.Lat.Strict A rad)(V:Paper.GaugeField N):
    YM.CF.Lat.Strict (fun W:Paper.GaugeField N=>A W-A V) rad:=by
  constructor
  · intro W p q h
    rw [Matrix.sub_apply,hA.stops W p q h,hA.stops V p q h,sub_self]
  · intro p q W W' h
    rw [Matrix.sub_apply,Matrix.sub_apply,hA.localU p q W W' h]

theorem actualBareEncoderStrictBlockCol432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(C:ℝ)(hC:0≤C)(hentry:∀p q:Paper.Component N,‖A V p q‖≤C)
    (j:SpinSite N):
    ∑i:SpinSite N,‖actualBareEncoderSpinBlock432 (A V) i j‖≤
      12*((2*rad+1:ℕ):ℝ)^4*C:=by
  classical
  let ball:=actualSiteBall rad j.1
  have h:∀i:SpinSite N,‖actualBareEncoderSpinBlock432 (A V) i j‖≤
      if i.1∈ball then 3*C else 0:=by
    intro i
    by_cases hi:i.1∈ball
    · rw [if_pos hi];exact actualBareEncoderBlockOpLe432 (A V) i j C hC hentry
    · rw [if_neg hi]
      have hd:rad<YM.Lattice.separation i.1 j.1:=by
        by_contra! hn;exact hi (actualMIDSeparationInBall _ _ _ (by rwa [YM.Lattice.separation_comm]))
      have hzero:actualBareEncoderSpinBlock432 (A V) i j=0:=by
        ext c d;exact hStrict.stops V (i.1,i.2,c) (j.1,j.2,d) hd
      rw [hzero,norm_zero]
  calc
    _≤∑i:SpinSite N,if i.1∈ball then 3*C else 0:=Finset.sum_le_sum fun i _=>h i
    _=4*(ball.card:ℝ)*(3*C):=by rw [Fintype.sum_prod_type];simp [Finset.sum_ite_mem];ring
    _≤4*((2*rad+1:ℕ):ℝ)^4*(3*C):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast ballCard rad j.1) (by norm_num))
        (by positivity)
    _=_:=by ring

theorem actualBareEncoderSingleMIDStrictDeltaRows432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)
    (C:ℝ)(hC:0≤C)
    (hentry:∀p q:Paper.Component N,
      ‖A (actualNumericalSingleMIDReplace432 V e g) p q-A V p q‖≤C*actualAdjointConductance432 g (V e))
    (stride:ℕ)(a:ℝ):
    (∀i:SpinSite N,∑j:SpinSite N,actualBareHullWeight432 rad stride a*
      ‖actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 V e g)) i j-
        actualBareEncoderSpinBlock432 (A V) i j‖≤
      actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C*actualAdjointConductance432 g (V e))) ∧
    (∀j:SpinSite N,∑i:SpinSite N,actualBareHullWeight432 rad stride a*
      ‖actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 V e g)) i j-
        actualBareEncoderSpinBlock432 (A V) i j‖≤
      actualBareHullWeight432 rad stride a*(12*((2*rad+1:ℕ):ℝ)^4*C*actualAdjointConductance432 g (V e))) :=by
  let F:=fun W=>A W-A V
  let W:=actualNumericalSingleMIDReplace432 V e g
  let δ:=actualAdjointConductance432 g (V e)
  have hδ:0≤δ:=by unfold δ actualAdjointConductance432;positivity
  have hF:YM.CF.Lat.Strict F rad:=actualBareStrictNumericalDelta432 A rad hStrict V
  have hFW:∀p q:Paper.Component N,‖F W p q‖≤C*δ:=hentry
  have hweight:0≤actualBareHullWeight432 rad stride a:=by unfold actualBareHullWeight432;positivity
  constructor
  · intro i
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((actualBareEncoderStrictBlockRow432 F rad hF W (C*δ) (mul_nonneg hC hδ) hFW i).trans_eq (by ring)) hweight
  · intro j
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((actualBareEncoderStrictBlockCol432 F rad hF W (C*δ) (mul_nonneg hC hδ) hFW j).trans_eq (by ring)) hweight

theorem actualBareEncoderSingleMIDStruckAnchor432
    (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)(hStrict:YM.CF.Lat.Strict A rad)
    (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2)(i j:SpinSite N)
    (hne:actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 V e g)) i j-
      actualBareEncoderSpinBlock432 (A V) i j≠0):
    i.1∈actualSiteBall (rad+2) e.1∨j.1∈actualSiteBall (rad+2) e.1:=by
  have he:=actualSingleMIDStrictBlockDeltaHit432 A rad hStrict V e g i j hne
  unfold actualBareHybridHull432 at he
  rcases (Finset.mem_filter.mp he).2 with hi|hj
  · left
    apply actualMIDSeparationInBall _ _ _
    change YM.Lattice.separation i.1 e.1≤rad+2 at hi
    rwa [YM.Lattice.separation_comm]
  · right
    apply actualMIDSeparationInBall _ _ _
    change YM.Lattice.separation j.1 e.1≤rad+2 at hj
    rwa [YM.Lattice.separation_comm]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareEncoderSingleMIDStrictDeltaRows432
#print axioms Step17Source.Occupied.Marked.actualBareEncoderSingleMIDStruckAnchor432
