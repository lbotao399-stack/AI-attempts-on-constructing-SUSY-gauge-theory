import ActualFirstVariableSameXBank432
import OriginalActualNativeAdjointPathLipschitz851
import Mathlib.Tactic

/-! Actual signed Paper transport perturbation on the literal stored-link
read list. No new route, no endpoint-only assumption, no change of AP cut.
Source draft; native replay pending. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851

private theorem actualPaperAdjointOpNormOne432 (g:Paper.SU2):
    ‖Paper.adjoint g‖=1:=by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (Paper.adjoint g)
  have hu:star (Paper.adjoint g)*Paper.adjoint g=1:=
    Matrix.mem_unitaryGroup_iff'.mp (Paper.adjoint_unitary g)
  rw [←Matrix.star_eq_conjTranspose,hu,norm_one] at h
  nlinarith [norm_nonneg (Paper.adjoint g)]

private theorem actualPaperAdjointInv432 (g:Paper.SU2):
    Paper.adjoint g⁻¹=star (Paper.adjoint g):=by
  have h:Paper.adjoint g*star (Paper.adjoint g)=1:=
    Matrix.mem_unitaryGroup_iff.mp (Paper.adjoint_unitary g)
  calc
    _=Paper.adjoint g⁻¹*(Paper.adjoint g*star (Paper.adjoint g)):=by rw [h,mul_one]
    _=star (Paper.adjoint g):=by rw [←mul_assoc,←Paper.adjoint_mul,inv_mul_cancel,Paper.adjoint_one,one_mul]

private theorem actualPaperAdjointInvDifference432 (g h:Paper.SU2):
    ‖Paper.adjoint g⁻¹-Paper.adjoint h⁻¹‖=‖Paper.adjoint g-Paper.adjoint h‖:=by
  rw [actualPaperAdjointInv432,actualPaperAdjointInv432,←star_sub]
  exact Matrix.l2_opNorm_conjTranspose _

variable {N:ℕ+}

theorem actualOccupiedPaperTransportDelta432 (U V:Paper.GaugeField N)
    (x:Paper.Lattice N)(q:List Step)(ε:ℝ)(hε:0≤ε)
    (hRead:∀e∈actualOccupiedPaperReadList x q,
        ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε):
    ‖Paper.adjoint (actualOccupiedPaperTransport U x q)-
      Paper.adjoint (actualOccupiedPaperTransport V x q)‖≤q.length*ε:=by
  induction q generalizing x with
  | nil => simp [actualOccupiedPaperTransport]
  | cons s q ih =>
    let x' := actualOccupiedPaperEnd x s
    let a : Paper.SU2 := match s with
      | .inl i=>U (x,i)
      | .inr i=>(U (x-Paper.unitStep i,i))⁻¹
    let b : Paper.SU2 := match s with
      | .inl i=>V (x,i)
      | .inr i=>(V (x-Paper.unitStep i,i))⁻¹
    have hab:‖Paper.adjoint a-Paper.adjoint b‖≤ε:=by
      cases s with
      | inl i =>
        exact hRead _ (by simp [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead])
      | inr i =>
        change ‖Paper.adjoint (U (x-Paper.unitStep i,i))⁻¹-
          Paper.adjoint (V (x-Paper.unitStep i,i))⁻¹‖≤ε
        rw [actualPaperAdjointInvDifference432]
        exact hRead _ (by simp [actualOccupiedPaperReadList,actualOccupiedPaperPositiveRead])
    have htail:=ih x' (fun e he=>hRead e (by
      simp only [actualOccupiedPaperReadList,List.mem_cons]; exact Or.inr he))
    let C:=Paper.adjoint (actualOccupiedPaperTransport U x' q)
    let D:=Paper.adjoint (actualOccupiedPaperTransport V x' q)
    have hC:‖C‖=1:=actualPaperAdjointOpNormOne432 _
    have hb:‖Paper.adjoint b‖=1:=actualPaperAdjointOpNormOne432 _
    change ‖Paper.adjoint (a*actualOccupiedPaperTransport U x' q)-
      Paper.adjoint (b*actualOccupiedPaperTransport V x' q)‖≤(q.length+1:ℕ)*ε
    rw [Paper.adjoint_mul,Paper.adjoint_mul]
    change ‖Paper.adjoint a*C-Paper.adjoint b*D‖≤_
    have he:Paper.adjoint a*C-Paper.adjoint b*D=
        (Paper.adjoint a-Paper.adjoint b)*C+Paper.adjoint b*(C-D):=by noncomm_ring
    rw [he]
    calc
      _≤‖(Paper.adjoint a-Paper.adjoint b)*C‖+‖Paper.adjoint b*(C-D)‖:=norm_add_le ..
      _≤‖Paper.adjoint a-Paper.adjoint b‖*‖C‖+
          ‖Paper.adjoint b‖*‖C-D‖:=add_le_add (norm_mul_le ..) (norm_mul_le ..)
      _≤_:=by rw [hC,hb,mul_one,one_mul,Nat.cast_add,Nat.cast_one]; nlinarith

theorem actualOccupiedPaperAPNorm432 (cut x:Paper.Lattice N)(q:List Step):
    ‖actualOccupiedPaperAP cut x q‖=1:=by
  induction q generalizing x with
  | nil=>simp [actualOccupiedPaperAP]
  | cons s q ih=>
    simp only [actualOccupiedPaperAP,norm_mul,ih]
    split <;> simp

/-- Literal scalar Fourier factor and AP sign unchanged across the two same
shape actual color bank paths. -/
theorem actualOccupiedPaperTransportCoefficientDelta432
    (U V:Paper.GaugeField N)(cut x:Paper.Lattice N)(q:List Step)(c:ℂ)
    (ε:ℝ)(hε:0≤ε)(hRead:∀e∈actualOccupiedPaperReadList x q,
      ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε):
    ‖(c*actualOccupiedPaperAP cut x q) •
      Paper.adjoint (actualOccupiedPaperTransport U x q)-
      (c*actualOccupiedPaperAP cut x q) •
      Paper.adjoint (actualOccupiedPaperTransport V x q)‖≤
      ‖c‖*(q.length*ε):=by
  rw [←smul_sub,norm_smul,norm_mul,actualOccupiedPaperAPNorm432,mul_one]
  exact mul_le_mul_of_nonneg_left (actualOccupiedPaperTransportDelta432 U V x q ε hε hRead) (norm_nonneg _)

theorem actualFirstVariableBandBlockCoeffDelta432
    (W:ℕ)(hW:0<W)(m:ℕ)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (x y:SpinSite N)(p:ActualOccupiedFourierPath)(ε:ℝ)(hε:0≤ε)
    (hRead:∀e∈actualOccupiedPaperReadList x.1 (actualOccupiedOrderedRoute p.1 p.2),
      ‖Paper.adjoint (U e)-Paper.adjoint (V e)‖≤ε):
    ‖actualFirstVariableBandBlockCoeff W hW m U cut x y p-
      actualFirstVariableBandBlockCoeff W hW m V cut x y p‖≤
      ‖actualFirstVariableOccupiedSpinFourier W hW m p.1 x.2 y.2/24‖*
        ((actualOccupiedOrderedRoute p.1 p.2).length*ε):=by
  unfold actualFirstVariableBandBlockCoeff
  split_ifs with h
  · exact actualOccupiedPaperTransportCoefficientDelta432 U V cut x.1
      (actualOccupiedOrderedRoute p.1 p.2) _ ε hε hRead
  · simp only [sub_self,norm_zero]; positivity

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOccupiedPaperTransportDelta432
#print axioms Step17Source.Occupied.Marked.actualFirstVariableBandBlockCoeffDelta432
