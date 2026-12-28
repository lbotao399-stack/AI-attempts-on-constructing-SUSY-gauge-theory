import XuGap.TensorDiagonal
import XuGap.PointParity

/-!
# The ordinary tensor representation and parity of a local field

Pure powers span each symmetric tensor. The only Lorentz input here is
their transformation under the original real group and its dotted action.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}

structure TensorLaw (P : PointParity R) (B₀ : TensorBasis V) : Prop where
  grade : ∀ (k : B₀.L.copy) (x : B₀.space k),
    P.sign (B₀.inject k x) = if B₀.L.odd k then -B₀.inject k x else B₀.inject k x
  turn : ∀ g k u d, R.act g (B₀.inject k (spinPairPower _ _ u d)) =
    B₀.inject k (spinPairPower _ _ (B.matrix g u) (dottedMap (B.matrix g) d))

variable (D : TensorLaw P B₀)

include D in
theorem TensorLaw.central_turn (a : B₀.L.copy → ℂ) (g : Λ) (v : V) :
    B₀.central a (R.act g v) = R.act g (B₀.central a v) := by
  suffices (B₀.central a).comp (R.act g) = (R.act g).comp (B₀.central a) from
    LinearMap.congr_fun this v
  apply B₀.ext
  intro k x
  refine LinearMap.congr_fun (f := ((B₀.central a).comp (R.act g)).comp (B₀.inject k))
    (g := ((R.act g).comp (B₀.central a)).comp (B₀.inject k)) ?_ x
  apply spinPair_ext
  intro u d
  simp only [LinearMap.comp_apply,D.turn,B₀.central_read,map_smul]

include D in
theorem TensorLaw.central_parity (a : B₀.L.copy → ℂ) (v : V) :
    P.sign (B₀.central a v) = B₀.central a (P.sign v) := by
  suffices P.sign.comp (B₀.central a) = (B₀.central a).comp P.sign from
    LinearMap.congr_fun this v
  apply B₀.ext
  intro k x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,B₀.central_read,map_smul,D.grade]
  split <;> simp [B₀.central_read]

include D in
theorem TensorLaw.odd_copy {v : V} (hv : P.sign v = -v) (i : B₀.L.indices)
    (hi : i ∈ (B₀.basis.repr v).support) : B₀.L.odd i.1 = true := by
  let a (k : B₀.L.copy) : ℂ := if B₀.L.odd k then -1 else 1
  have e : P.sign = B₀.central a := by
    apply B₀.ext
    intro k x
    rw [D.grade,B₀.central_read]
    simp [a,ite_smul]
  rw [e] at hv
  have h := B₀.central_coordinate a v i
  rw [hv,map_neg,Finsupp.neg_apply] at h
  by_contra ne
  simp only [a,if_neg ne,one_mul] at h
  apply Finsupp.mem_support_iff.mp hi
  linear_combination -h / 2

#print axioms XuGap.TensorLaw.central_turn
#print axioms XuGap.TensorLaw.central_parity
#print axioms XuGap.TensorLaw.odd_copy

end XuGap
