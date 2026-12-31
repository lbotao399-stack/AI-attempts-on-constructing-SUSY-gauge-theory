import ActualOrdinaryEllPhysicalFiniteLinearity432
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

/-- Actual signed integer exponent length in four PHYSICAL
momentum axes, no finite-period shortest representative. -/
def actualOrdinaryEllCoverLength432 (z:LiftVector):ℕ:=
  ∑ i,(z i).natAbs

theorem actualSummableSignedGeom432 (r:ℝ)(hr:0≤r)(h1:r<1):
    Summable (fun n:ℤ=>r^n.natAbs):=by
  have h:=summable_geometric_of_lt_one hr h1
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using h,by simpa using h⟩

theorem actualSummableNonnegativeProduct432 {A B:Type}
    (f:A→ℝ)(g:B→ℝ)(hf:Summable f)(hg:Summable g)
    (hf0:0≤f)(hg0:0≤g):
    Summable (fun p:A×B=>f p.1*g p.2):=by
  apply (summable_prod_of_nonneg (fun p=>mul_nonneg (hf0 p.1) (hg0 p.2))).mpr
  constructor
  · intro a
    exact hg.mul_left (f a)
  · simp_rw [tsum_mul_left]
    exact hf.mul_right _

/-- Exact four-axis enumeration of integral cover lifts. -/
def actualOrdinaryEllLiftEquiv432 : LiftVector≃(ℤ×ℤ×ℤ×ℤ) where
  toFun z:=(z 0,z 1,z 2,z 3)
  invFun p:=![p.1,p.2.1,p.2.2.1,p.2.2.2]
  left_inv z:=by funext i; fin_cases i <;> rfl
  right_inv p:=rfl

/-- Genuine four-dimensional product geometric majorant on all
actual lifted integer displacements. No lattice-volume factor. -/
theorem actualOrdinaryEllCoverGeomSummable432
    (r:ℝ)(hr:0≤r)(h1:r<1):
    Summable (fun z:LiftVector=>r^(actualOrdinaryEllCoverLength432 z)):=by
  let f:ℤ→ℝ:=fun n=>r^n.natAbs
  have hf:Summable f:=actualSummableSignedGeom432 r hr h1
  have hf0:0≤f:=fun _=>pow_nonneg hr _
  have h2:=actualSummableNonnegativeProduct432 f f hf hf hf0 hf0
  have h3:=actualSummableNonnegativeProduct432 f
    (fun p:ℤ×ℤ=>f p.1*f p.2) hf h2 hf0
    (fun p=>mul_nonneg (hf0 _) (hf0 _))
  have h4:=actualSummableNonnegativeProduct432 f
    (fun p:ℤ×ℤ×ℤ=>f p.1*(f p.2.1*f p.2.2)) hf h3 hf0
    (fun p=>mul_nonneg (hf0 _) (mul_nonneg (hf0 _) (hf0 _)))
  apply actualOrdinaryEllLiftEquiv432.symm.summable_iff.mp
  simpa [actualOrdinaryEllCoverLength432,actualOrdinaryEllLiftEquiv432,
    Fin.sum_univ_four,pow_add,f,mul_assoc] using h4

/-- ACTUAL physical Fourier coefficient absolute summability
from the actual contour decay bound in the literal exponent
units. This pays the precise Author hEll receipt. The cap
must still be derived for the actual positive-contour ell symbol. -/
theorem actualOrdinaryEllCoverAbsFromDecay432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η C:ℝ)(hη:0<η)(hC:0≤C)
    (hcap:∀(z:LiftVector)(p q:HistTwo),
      |actualOrdinaryStationaryEllCoeff gaugeHs row z p q|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    ActualOrdinaryEllCoverAbsSummable432 gaugeHs row:=by
  intro p q
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _)
    (fun z=>hcap z p q)
  apply Summable.mul_left
  have h:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
    (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
  convert h using 1
  funext z
  rw [←Real.exp_nat_mul]
  congr 1
  ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllCoverGeomSummable432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllCoverAbsFromDecay432
