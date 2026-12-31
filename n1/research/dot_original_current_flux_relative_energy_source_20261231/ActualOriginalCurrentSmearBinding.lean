import LatticeGap.FilledWeightSevenHalvesOddRead
import LatticeDag.Ordered.Bridge
import PairedWords.Original

/-! Original 24 bare weight-seven-halves physical current carrier
into the literal OLD R.smear / scalar / ordered-word source.
A genuine selected chronology must supply the actual R.ren
column equality below, with the SAME selected ordered inverse
matrix list and v. This lemma does not fit or infer v from a
finite normalized expectation. No second Pf division. -/
noncomputable section
namespace LatticeGap.FilledWeightSevenHalves
open FilledCentered FilledWeightSevenHalvesOddRead
open LatticeDag.Ordered LatticeDag.BoundsSplit
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem originalCurrentOrderGenerator (i:Slot n):
    order (FreeAlgebra.ι ℂ i)=FreeAlgebra.ι ℂ i:=by
  unfold order
  change Finsupp.linearCombination ℂ _
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ i))=_
  have h:FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Slot n)
      (FreeAlgebra.ι ℂ i)=Finsupp.single (FreeMonoid.of i) 1:=by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h]
  simp [orderWord]

theorem originalCurrentOrderRow (f:NativeRow n):order (row f)=row f:=by
  unfold row
  simp only [map_sum,map_smul,originalCurrentOrderGenerator]

/-- Curvature factor is a scalar in Obs, with exactly one actual
spin row, hence order subtracts no internal contact. -/
theorem originalCurrentPairOrder (a:ℝ)(U:Config n)(x:Site n)
    (ρ σ α:Fin 4)(c:Fin 3):
    order (polyAt a U x (pairRaw ρ σ α c))=
      polyAt a U x (pairRaw ρ σ α c):=by
  let z:ℂ:=((a^(-(4:ℝ)/2):ℝ):ℂ)*
    (curvatureCoord U x ρ σ c:ℂ)*((a^(-(3:ℝ)/2):ℝ):ℂ)
  have he:polyAt a U x (pairRaw ρ σ α c)=
      z • row (spinDiffs U [] (x,α,c)):=by
    rw [pair_eq]
    simp only [map_mul,curvGen,spinGen,polyAt,FreeAlgebra.lift_ι_apply,factorAt,
      Letter.weight,List.foldr_nil]
    simp [z,smul_mul_assoc,mul_smul_comm,←Algebra.smul_def,smul_smul,mul_assoc]
  rw [he,map_smul,originalCurrentOrderRow]

theorem originalCurrentSelectedOrder (a:ℝ)(U:Config n)(x:Site n)
    (v:CurrentIndex→ℂ):
    order (polyAt a U x (selectedRaw v))=polyAt a U x (selectedRaw v):=by
  simp only [selectedRaw,currentRaw,map_sum,map_smul,originalCurrentPairOrder]

variable {tr:Trajectory}(D:Notes tr)(i N:ℕ)(V:Label)(f:Test)
variable (v:CurrentIndex→ℂ)
local notation "a" => tr.a N

/-- The supplied column is exactly the actual original
R.ren V at gamma=[] after fixed chronological inversion.
No derivative descendants or coarser target dictionary. -/
theorem originalSelectedCurrentSmear
    (h:D.R.ren i N V=Finsupp.single [] (selectedRaw v))
    (U:Config ((massless tr).size i N)):
    D.R.smear i N V f U=
      currentSmear a U (fun x=>f ((massless tr).pos i N x)) v:=by
  unfold Renormalization.smear currentSmear
  rw [h]
  simp only [Finsupp.sum_single_index,profile,List.foldr_nil,map_zero,smul_zero]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_smul]
  push_cast
  rfl

theorem originalSelectedCurrentOddMean
    (h:D.R.ren i N V=Finsupp.single [] (selectedRaw v)):
    expect (tr.β i N) 0 (D.R.smear i N V f)=0:=by
  rw [show D.R.smear i N V f=fun U=>
    currentSmear a U (fun x=>f ((massless tr).pos i N x)) v from
      funext (originalSelectedCurrentSmear D i N V f v h)]
  exact actual_odd_mean_zero a (tr.a_pos N) (tr.β i N) 0 _ v

theorem originalSelectedCurrentOrderedSmear
    (h:D.R.ren i N V=Finsupp.single [] (selectedRaw v))
    (U:Config ((massless tr).size i N)):
    order (D.R.smear i N V f U)=D.R.smear i N V f U:=by
  rw [originalSelectedCurrentSmear D i N V f v h U]
  unfold currentSmear
  simp only [map_sum,map_smul,originalCurrentSelectedOrder]

/-- Actual Notes scalar is zero on this odd source by the
physical parity/selected registration, not a fresh centering.
Therefore the original ordered atMark equals the same physical
selected single-grid current polynomial. -/
theorem originalSelectedCurrentAtMark
    (h:D.R.ren i N V=Finsupp.single [] (selectedRaw v))
    (hz:D.z i N V f=0)(U:Config ((massless tr).size i N)):
    PairedWords.atMark D i N V f U=
      currentSmear a U (fun x=>f ((massless tr).pos i N x)) v:=by
  unfold PairedWords.atMark
  rw [originalSelectedCurrentOrderedSmear D i N V f v h U,hz,map_zero,sub_zero]
  exact originalSelectedCurrentSmear D i N V f v h U

end LatticeGap.FilledWeightSevenHalves
#print axioms LatticeGap.FilledWeightSevenHalves.originalSelectedCurrentSmear
#print axioms LatticeGap.FilledWeightSevenHalves.originalSelectedCurrentAtMark
