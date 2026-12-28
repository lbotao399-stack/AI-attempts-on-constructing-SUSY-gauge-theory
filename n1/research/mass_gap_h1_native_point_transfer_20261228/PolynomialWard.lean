import XuGap.LocalPolynomial
import XuGap.ActualWardLocalityScaledRoster
import XuGap.ActualCompactSmearRegular
import XuGap.ColumnSupport

/-! Pass from the compact generators to same-parity linear combinations
and arbitrary graded products. Each variation keeps its original region. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {A B : Module.End ℂ S.resolution.smooth}

theorem poly_sub (a : LocalPolynomial X.fields O p A)
    (b : LocalPolynomial X.fields O p B) :
    LocalPolynomial X.fields O p (A-B) := by
  have h : (-1:ℂ) • B = -B := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.smul_apply,neg_smul,one_smul,LinearMap.neg_apply]
  rw [sub_eq_add_neg,← h]
  exact a.add (b.scale _)

theorem poly_regular (a : LocalPolynomial X.fields O p A) :
    ActualSeminormRegular S A := by
  induction a with
  | zero _ => exact fun m => ⟨m,0,le_rfl,fun _ => by simp⟩
  | unit => exact ActualSeminormRegular.one S
  | basic i f hf _ => exact actualCompactSmear_regular X.fields i f hf
  | add _ _ h g => exact ActualSeminormRegular.add S h g
  | scale z _ h => exact ActualSeminormRegular.smul S h z
  | product _ _ h g => exact ActualSeminormRegular.mul S h g

theorem poly_linear (a : A ∈ actualLocalLinearRow X.fields O p) :
    LocalPolynomial X.fields O p A := by
  induction a using Submodule.span_induction with
  | mem Y h =>
    obtain ⟨i,f,hf,hs,rfl,rfl⟩ := h
    exact .basic _ _ hf hs
  | zero => exact .zero p
  | add _ _ _ _ h g => exact .add h g
  | smul z _ _ h => exact .scale z h

theorem poly_product_diff {Q : Module.End ℂ S.resolution.smooth}
    (a : LocalPolynomial X.fields O p A) (b : LocalPolynomial X.fields O q B)
    (c : LocalPolynomial X.fields O (!p) (gradedDiff Q A p))
    (d : LocalPolynomial X.fields O (!q) (gradedDiff Q B q)) :
    LocalPolynomial X.fields O (!(p ^^ q)) (gradedDiff Q (A*B) (p ^^ q)) := by
  cases p <;> cases q
  · convert (c.product b).add (a.product d) using 1
    simp [gradedDiff,oddDiff,add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
  · convert (c.product b).add (a.product d) using 1
    simp [gradedDiff,oddDiff,add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
    abel
  · convert poly_sub (c.product b) (a.product d) using 1
    simp [gradedDiff,oddDiff,add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
    abel
  · convert poly_sub (c.product b) (a.product d) using 1
    simp [gradedDiff,oddDiff,add_mul,mul_add,sub_mul,mul_sub,mul_assoc]
    abel

theorem poly_diff (w : WardLocality X.fields) (z : ℂ)
    (a : LocalPolynomial X.fields O p A) :
    LocalPolynomial X.fields O (!p) (gradedDiff (X.fields.susy.spin z) A p) := by
  induction a with
  | zero p =>
    convert LocalPolynomial.zero (!p) using 1
    cases p <;> simp [gradedDiff,oddDiff]
  | unit =>
    convert LocalPolynomial.zero true using 1
    simp [gradedDiff,oddDiff]
  | basic i f hf hs =>
    exact poly_linear (actualWardLocality_localLinear X.fields w z O _ i f hf hs rfl)
  | @add p a b _ _ h g =>
    convert h.add g using 1
    cases p <;> simp [gradedDiff,oddDiff] <;> noncomm_ring
  | @scale p a c _ h =>
    convert h.scale c using 1
    cases p <;> simp [gradedDiff,oddDiff,mul_smul_comm,smul_mul_assoc,smul_add,smul_sub]
  | product h g a b => exact poly_product_diff h g a b

theorem poly_square (w : WardLocality X.fields) (z : ℂ)
    (a : LocalPolynomial X.fields O false A) :
    LocalPolynomial X.fields O false
      (oddDiff (X.fields.susy.spin z * X.fields.susy.spin z) A) := by
  convert poly_diff w z (poly_diff w z a) using 1
  simp [gradedDiff,oddDiff,sub_mul,mul_sub,mul_assoc]

#print axioms XuGap.NativeSchwartz.poly_sub
#print axioms XuGap.NativeSchwartz.poly_regular
#print axioms XuGap.NativeSchwartz.poly_linear
#print axioms XuGap.NativeSchwartz.poly_product_diff
#print axioms XuGap.NativeSchwartz.poly_diff
#print axioms XuGap.NativeSchwartz.poly_square
end XuGap.NativeSchwartz
