import ActualBareHybridProjectionLabelRebind432

/-! Exact original countable bare projection path WEIGHT registration,
completing the already structural coefficient/read label decoder.
Every capped 2k block charges its original full physical hull,
not endpoint distance. Terminal Unit identity has weight1 even
when its coefficient is zero. Source-only native client. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper Step17Source.Occupied.HardTwo YM.CF
open scoped Matrix
variable {N:ℕ+}{Read:Type}

def actualBareHullWeight432 (rad stride:ℕ)(a:ℝ):ℝ:=
  Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))

theorem actualBarePowerLabelWeight432 (A:Paper.FieldOp N)(rad:ℕ)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)
    (n:ℕ)(i j:SpinSite N)(p:ActualBarePowerLabel432 N n i j):
    (ActualCountableColorPath.pow (actualBarePhysicalBlockBank A rad readMap stride a) n).weight i j
      (actualBarePowerEncode432 A rad readMap stride a n i j p)=
      (actualBareHullWeight432 rad stride a)^n:=by
  induction n generalizing i j with
  | zero=>rfl
  | succ n ih=>
    rcases p with ⟨l,u,p⟩
    simp only [actualBarePowerEncode432,ActualCountableColorPath.pow,
      ActualCountableColorPath.mul]
    rw [ih l j p]
    unfold actualBareHullWeight432
    rw [pow_succ']
    rfl

theorem actualBareResidualEncodeWeight432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)
    (n:ℕ)(r:Fin actualBareSignBlockLength)(i l j:SpinSite N)
    (d:ActualBarePowerLabel432 N n i l)(t:ActualBarePowerLabel432 N r.val l j):
    (actualBareResidualBank432 V readMap stride a n r.val).weight i j
      (actualBareResidualEncode432 V readMap stride a n r i l j d t)=
      (actualBareHullWeight432 (2*actualBareSignBlockLength) stride a)^n*
      (actualBareHullWeight432 2 stride a)^r.val:=by
  simp only [actualBareResidualBank432,actualBareResidualEncode432,r.isLt,if_pos,
    ActualCountableColorPath.mul]
  rw [actualBarePowerLabelWeight432,actualBarePowerLabelWeight432]

def actualBareProjectionLabelWeight432 (stride:ℕ)(a:ℝ)(i j:SpinSite N):
    ActualBareProjectionLabel432 N i j→ℝ
  | .inl _=>1
  | .inr q=>actualBareHullWeight432 1 stride a*
      ((actualBareHullWeight432 (2*actualBareSignBlockLength) stride a)^q.n*
       (actualBareHullWeight432 2 stride a)^q.r.val)

theorem actualBareProjectionEncodeWeight432 (V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)
    (i j:SpinSite N)(p:ActualBareProjectionLabel432 N i j):
    (actualBareInitialMIDColorProjectionBank V readMap stride a).weight i j
      (actualBareProjectionEncode432 V readMap stride a i j p)=
      actualBareProjectionLabelWeight432 stride a i j p:=by
  cases p with
  | inl u=>rfl
  | inr q=>
    simp only [actualBareProjectionEncode432,actualBareProjectionLabelWeight432,
      actualBareInitialMIDColorProjectionBank,ActualCountableColorPath.scale,
      ActualCountableColorPath.add,ActualCountableColorPath.mul,ActualCountableColorPath.series,
      actualBarePhysicalBlockBank]
    rw [←actualBareResidualEncodeWeight432 V readMap stride a q.n q.r q.afterH q.afterD j q.d q.t]
    rfl

/-- At the same original physical read rate and stride, the two
numerical hybrid arrays have the identical encoded weight for every
label; coefficient and original complete read equality are the prior
actual encoder theorems, not inferred from this weight relation. -/
theorem actualBareProjectionHybridWeightEq432 (U V:Paper.GaugeField N)
    (readMap:ActualMidStoredLink432 N→List Read)(stride:ℕ)(a:ℝ)
    (i j:SpinSite N)(p:ActualBareProjectionLabel432 N i j):
    (actualBareInitialMIDColorProjectionBank U readMap stride a).weight i j
      (actualBareProjectionEncode432 U readMap stride a i j p)=
    (actualBareInitialMIDColorProjectionBank V readMap stride a).weight i j
      (actualBareProjectionEncode432 V readMap stride a i j p):=by
  rw [actualBareProjectionEncodeWeight432,actualBareProjectionEncodeWeight432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProjectionEncodeWeight432
