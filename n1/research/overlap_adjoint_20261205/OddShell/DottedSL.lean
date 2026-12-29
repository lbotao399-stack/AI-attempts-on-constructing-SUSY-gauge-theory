import OddShell.DottedContinuation
import OddShell.TensorWords
import OddShell.ShearGeneration

/-! Independent determinant-one transformations of the dotted factor from the real Lorentz tensor law. -/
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
    {P : PointParity R} {B₀ : TensorBasis V} (D : TensorLaw P B₀)
    (Y : SpecialTensor R)
    (fixed : ∀ g, R.act g F.X = F.X ∧ R.act g F.Xstar = F.Xstar)

include D fixed in
theorem independent_shear (b : Bool) (w : ℂ) :
    ∃ T, DottedAction Y B₀ (spinShear b w) T := by
  obtain ⟨M,N,m,n,h,hM,hN⟩ := spinShear.path b w
  choose r hr using fun t : ℝ => B.full (M t) (h t).1
  have hd (t : ℝ) : dottedMap (B.matrix (r t)) = N t := by rw [hr,(h t).2]
  obtain ⟨T,p,he⟩ := pair_polynomial_lift M N m n B.matrix R.act
    (tensor_word_sum R D) r hr hd
  rw [← hN]
  exact ⟨T Complex.I,continued_dotted_action Y B₀ D.turn fixed M N m n r hr hd T p he hM⟩

include D fixed in
theorem independent_dotted (M : Module.End ℂ WeylPair) (h : unitSpin M) :
    ∃ T, DottedAction Y B₀ M T := by
  refine spinShear.generate (fun N => ∃ T, DottedAction Y B₀ N T)
    (independent_shear D Y fixed) ?_ M h
  rintro _ _ ⟨A,a⟩ ⟨E,b⟩
  exact ⟨A*E,a.mul b⟩

#print axioms XuGap.NativeSchwartz.independent_shear
#print axioms XuGap.NativeSchwartz.independent_dotted
end XuGap.NativeSchwartz
