import OddShell.DottedAction
import OddShell.LineSlots

/-! Only the real Lorentz transformations enter the continuation of the seven types of dotted field identities. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (Y : SpecialTensor R) (B₀ : TensorBasis V)
    (turn : ∀ g k u d, R.act g (B₀.inject k (spinPairPower _ _ u d)) =
       B₀.inject k (spinPairPower _ _ (B.matrix g u) (dottedMap (B.matrix g) d)))
    (fixed : ∀ g, R.act g F.X = F.X ∧ R.act g F.Xstar = F.Xstar)
    (M N : ℂ → Module.End ℂ WeylPair)
    (m : ∀ u i, linePolynomial (fun z => M z u i))
    (n : ∀ u i, linePolynomial (fun z => N z u i))
    (r : ℝ → Λ) (hr : ∀ t : ℝ, B.matrix (r t) = M t)
    (hd : ∀ t : ℝ, dottedMap (B.matrix (r t)) = N t)
    (T : ℂ → Module.End ℂ V) (p : ∀ v, fieldPolynomial fun z => T z v)
    (he : ∀ t : ℝ, T t = R.act (r t))

include turn fixed m n hr hd p he in
theorem continued_dotted_action {z : ℂ} (hz : M z = 1) :
    DottedAction Y B₀ (N z) (T z) := by
  constructor
  · intro i v
    have eq := (p (spinEval (spinUnit i) F.Q v)).real_ext
      (fieldPolynomial.charge (m (spinUnit i)) F.Q (p v))
      (fun t => by rw [he,← hr]; exact R.left _ _ _) z
    rw [hz,Module.End.one_apply,show spinEval (spinUnit i) F.Q = F.Q i from
      spinColumn_unit F.Q i] at eq
    exact eq
  · intro d v
    exact (p (F.rightHook.q d v)).real_ext
      (fieldPolynomial.charge (n d) F.bar (p v))
      (fun t => by rw [he,← hd]; exact R.right _ _ _) z
  · intro i d
    have hj (j : Fin 2) : fieldPolynomial (fun t => F.rightHook.j j (N t d)) :=
      fieldPolynomial.column (n d) (fun k _ => F.J j k)
        (fun _ => fieldPolynomial.constant _)
    have e := (p (F.axialState (spinUnit i,d))).real_ext
      (fieldPolynomial.column (m (spinUnit i)) _ hj)
      (fun t => by rw [he,R.axial,F.axial_eval,hd,hr]) z
    rw [hz,Module.End.one_apply,F.axial_eval] at e
    rw [show spinEval (spinUnit i) (fun j => F.rightHook.j j d) = F.rightHook.j i d from
      spinColumn_unit (fun j => F.rightHook.j j d) i,show spinEval (spinUnit i) (fun j => F.rightHook.j j (N z d)) =
      F.rightHook.j i (N z d) from spinColumn_unit (fun j => F.rightHook.j j (N z d)) i] at e
    exact e
  · exact (p F.X).real_ext (fieldPolynomial.constant F.X)
      (fun t => by rw [he]; exact (fixed _).1) z
  · exact (p F.Xstar).real_ext (fieldPolynomial.constant F.Xstar)
      (fun t => by rw [he]; exact (fixed _).2) z
  · intro d
    exact (p _).real_ext (fieldPolynomial.dotted (n d) 4 Y.table)
      (fun t => by rw [he,Y.rotate,hd]) z
  intro k u d
  have e := (p (B₀.inject k (spinPairPower _ _ u d))).real_ext
    (fieldPolynomial.pure (m u) (n d) _ _ (B₀.inject k))
    (fun t => by rw [he,turn,hd,hr]) z
  rwa [hz,Module.End.one_apply] at e

#print axioms XuGap.NativeSchwartz.continued_dotted_action
end XuGap.NativeSchwartz
