import Step05ActualRawTopPhysicalCovariantLeafPrice432Rebound
import Step05ActualRawTopLiftedExpMajorant432

noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

/-- The original lifted row label may have multiple geometric
occurrences with the same finite endpoint. No endpoint quotient. -/
theorem rawTopPhysicalEllLeafAbsolute432 {I:Type*}
    (A:RawTopPhysicalPotential432 n)(x:Site n)
    (p:I→List Step)(i j:I→Fin 4)(c:I→ℝ)(a:Fin 3)
    (B u w:ℝ)(hB:0≤B)
    (hA:∀e,‖rawTopPhysicalStoredMatrix432 A e‖≤B)
    (hu:2*|w| *B ≤ u)
    (hc:Summable fun z=>|c z| *Real.exp (u*(p z).length)):
    Summable fun zk:I×ℕ=>
      ‖c zk.1*w^zk.2*rawTopPhysicalCovFaceCoeff432 A x (p zk.1)
        (i zk.1) (j zk.1) zk.2 a‖:=by
  let C:=‖rawTopColorCoeffCLM432 a‖*‖rawTopLieProjectionCLM432‖
  let G:=fun zk:I×ℕ=>|c zk.1| *C*((|w| *((2*((p zk.1).length:ℝ)+4)*B))^zk.2/(zk.2.factorial:ℝ))
  have hG:Summable G:=
    rawTopLiftedExpMajorant432 c (fun z=>(p z).length) C B |w| u
      (by dsimp [C];positivity) hB (abs_nonneg _) hu hc
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hG
  intro zk
  rcases zk with ⟨z,k⟩
  simp only [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _≤|c z| *|w|^k*(C*(((2*((p z).length:ℝ)+4)*B)^k/(k.factorial:ℝ))):=
      mul_le_mul_of_nonneg_left
        (rawTopPhysicalCovariantLeafPrice432 A x (p z) (i z) (j z) k a B hB hA) (by positivity)
    _=G (z,k):=by dsimp [G];rw [mul_pow (|w|) ((2*((p z).length:ℝ)+4)*B)];ring

/-- Physical row evaluation as the absolutely convergent
Taylor sum: exact per-leaf real chart HasSum, then Fubini.
The coefficient source is the actual lifted Fourier roster
at registration, not an independent reassigned fit. -/
theorem rawTopPhysicalEllLeafTsum432 {I:Type*}
    (A:RawTopPhysicalPotential432 n)(x:Site n)
    (p:I→List Step)(i j:I→Fin 4)(c:I→ℝ)(a:Fin 3)
    (B u w:ℝ)(hB:0≤B)
    (hA:∀e,‖rawTopPhysicalStoredMatrix432 A e‖≤B)
    (hu:2*|w| *B ≤ u)
    (hc:Summable fun z=>|c z| *Real.exp (u*(p z).length)):
    (∑' z:I,c z*rawTopRealCovFaceValue432 A w x (p z) (i z) (j z) a)=
      ∑' k:ℕ,∑' z:I,c z*w^k*rawTopPhysicalCovFaceCoeff432 A x (p z)
        (i z) (j z) k a:=by
  have h:Summable fun zk:I×ℕ=>
      c zk.1*w^zk.2*rawTopPhysicalCovFaceCoeff432 A x (p zk.1)
        (i zk.1) (j zk.1) zk.2 a:=
    (rawTopPhysicalEllLeafAbsolute432 A x p i j c a B u w hB hA hu hc).of_norm
  rw [h.tsum_comm]
  apply tsum_congr
  intro z
  have hh:=(rawTopRealCovFaceHasSum432 A w x (p z) (i z) (j z) a).mul_left (c z)
  simpa [mul_assoc] using hh.tsum_eq.symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalEllLeafAbsolute432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalEllLeafTsum432
