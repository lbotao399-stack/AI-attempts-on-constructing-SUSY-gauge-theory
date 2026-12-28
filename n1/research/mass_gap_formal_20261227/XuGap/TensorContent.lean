import XuGap.ColumnSum

/-!
# Dotted content is a consequence of the tensor law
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
variable (D : TensorLaw P B₀)

include D in
theorem TensorLaw.recover (v : V) (hl : B₀.leftSquare v = 0) (hp : P.sign v = -v) :
    ∃ N : ℕ, ∀ k ≥ N, v = ∑ n ∈ Finset.range k, ∑ i, B₀.column n i v (dottedBasis n i) := by
  let s := (B₀.basis.repr v).support
  let f : B₀.L.indices → ℕ := fun i => B₀.L.dotted i.1
  refine ⟨s.sup f + 1,fun k hk => ?_⟩
  rw [← B₀.recover_read,← B₀.decompose v,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : f i < k := lt_of_le_of_lt (Finset.le_sup (f := f) hi) hk
  rw [map_smul,B₀.recover_basis i (B₀.left_zero hl i hi) (D.odd_copy hp i hi) k h]

def TensorLaw.content (D : TensorLaw P B₀) {W : PointRotation (F.rightHook.q (spinUnit 1))}
    (a : W.act = B₀.axis diagonalRate) : DottedContent (D.left a) where
  op := B₀.rightSquare
  rotate := D.central_turn _
  blocks := B₀.column
  covariant n i s := (D.column n i s).1
  parity n i s := (D.column n i s).2.1
  casimir n i s := (D.column n i s).2.2
  finite := D.recover

#print axioms XuGap.TensorLaw.recover

end XuGap
