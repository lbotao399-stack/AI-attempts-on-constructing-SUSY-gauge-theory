import ActualCorrectedSelectedPostGraphPricesJan02
import ActualOldColorPathLiftIso432
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Fixed one-LABEL upper envelope on a genuine field/chart family.
An analytic common per-label upper bound is required to prove its
boundedness and weighted row sum; the sup definition never supplies
that bound itself. No signed path sum, arbitrary price callback,
or new control-flow branch. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {Z:Type}

def actualStaticRealLabelSupJan02(f:Z→ℝ):ℝ:=sSup (Set.range f)

theorem actualStaticRealLabelSupBddJan02(f:Z→ℝ)(b:ℝ)(hb:∀z,f z≤b):
    BddAbove (Set.range f):=by
  refine ⟨b,?_⟩
  rintro x ⟨z,rfl⟩
  exact hb z

theorem actualStaticRealLabelSupDominatesJan02(f:Z→ℝ)
    (h:∃b:ℝ,∀z,f z≤b)(z:Z):f z≤actualStaticRealLabelSupJan02 f:=by
  obtain ⟨b,hb⟩:=h
  exact le_csSup (actualStaticRealLabelSupBddJan02 f b hb) ⟨z,rfl⟩

theorem actualStaticRealLabelSupUpperJan02(f:Z→ℝ)(z0:Z)(b:ℝ)(hb:∀z,f z≤b):
    actualStaticRealLabelSupJan02 f≤b:=by
  apply csSup_le ⟨f z0,⟨z0,rfl⟩⟩
  rintro x ⟨z,rfl⟩
  exact hb z

theorem actualStaticRealLabelSupNonnegJan02(f:Z→ℝ)(z0:Z)
    (h:∃b:ℝ,∀z,f z≤b)(h0:0≤f z0):0≤actualStaticRealLabelSupJan02 f:=
  h0.trans (actualStaticRealLabelSupDominatesJan02 f h z0)

variable {I J Read:Type}
variable (A:Z→ActualCountableColorPath I J Read)(z0:Z)
variable (iso:∀z,ActualOldColorPathLiftIso432 (A z0) (A z))

/-- Single original labelled 3×3 block, all actual internal color
contractions done but never summed over other path labels. -/
def actualStaticBlockLabelSupJan02(i:I)(j:J)(p:(A z0).Path i j):ℝ:=
  actualStaticRealLabelSupJan02 (fun z=>‖(A z).coeff i j ((iso z).shape i j p)‖)

variable (finitePrice:∀i j p,∃b:ℝ,∀z,‖(A z).coeff i j ((iso z).shape i j p)‖≤b)

def actualStaticBlockMajorantJan02(z:Z):ActualColorLabelMajorantJan02 (A z) where
  price i j q:=actualStaticBlockLabelSupJan02 A z0 iso i j (((iso z).shape i j).symm q)
  nonneg i j q:=actualStaticRealLabelSupNonnegJan02 _ z0 (finitePrice i j _) (norm_nonneg _)
  bound i j q:=by
    have h:=actualStaticRealLabelSupDominatesJan02
      (fun z'=>‖(A z').coeff i j ((iso z').shape i j (((iso z).shape i j).symm q))‖)
      (finitePrice i j _) z
    simpa [actualStaticBlockLabelSupJan02] using h

theorem actualStaticBlockMajorantSamePriceJan02(z:Z)(i:I)(j:J)(p:(A z0).Path i j):
    (actualStaticBlockMajorantJan02 A z0 iso finitePrice z).price i j ((iso z).shape i j p)=
      actualStaticBlockLabelSupJan02 A z0 iso i j p:=by
  simp [actualStaticBlockMajorantJan02]

/-- Pointwise comparison to a genuine common per-label analytic
majorant, which THEN supplies the summable weighted envelope by
positive row/column comparison. No norm of a sum over path labels. -/
theorem actualStaticBlockLabelSupUpperJan02(i:I)(j:J)(p:(A z0).Path i j)(b:ℝ)
    (hb:∀z,‖(A z).coeff i j ((iso z).shape i j p)‖≤b):
    actualStaticBlockLabelSupJan02 A z0 iso i j p≤b:=
  actualStaticRealLabelSupUpperJan02 _ z0 b hb

end
end Step17Source.Occupied.Marked
