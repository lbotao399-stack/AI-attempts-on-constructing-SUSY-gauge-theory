import XuGap.CurrentFrame

/-!
# The covariant scalar insertion in the angular Wilson expansion

The local sum for the insertion of O against S in both orders is
linear in O. At O equal to S it gives twice the scalar local sum.
Choose one equivariant truncation in whole tensor multiplets.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)
variable {I : Type} {P₀ : Separated I V} {Φ : AngularWord P₀ Unit} {L : FinitePart}
    {a₀ : MeanWard F u Φ}

structure MeanInsertion (P : PointParity R)
    (W : PointRotation (F.rightHook.q (spinUnit 1))) (s : V)
    (Φ : AngularWord P₀ Unit) where
  coeff : ℝ → Module.End ℂ V
  scalar : ∀ᶠ t in atTop, coeff t s = (2:ℂ) • Φ.localSum () t
  parity : ∀ᶠ t in atTop, ∀ v, P.sign (coeff t v) = coeff t (P.sign v)
  rotate : ∀ᶠ t in atTop, ∀ g v, R.act g (coeff t v) = coeff t (R.act g v)
  cartan : ∀ᶠ t in atTop, ∀ v, W.act (coeff t v) = coeff t (W.act v)

variable (M : MeanInsertion P W s Φ)

def MeanInsertion.reads (a₀ : MeanWard F u Φ) :=
  ∀ᶠ t in atTop, AngularWord.fieldSum a₀.U u t = M.coeff t (F.rayCurrent u)

theorem AngularWord.fixed_sum (Φ : AngularWord P₀ Unit) (L : FinitePart)
    (T : Module.End ℂ V) (e : ∀ᶠ t in atTop, T (Φ.localSum () t) = Φ.localSum () t) :
    T (Φ.part L ()) = Φ.part L () := by
  apply P₀.detects
  intro i
  have a := L.scalar (Φ.local_value L ((P₀.eval i).comp T) ())
  have b := L.scalar (Φ.local_value L (P₀.eval i) ())
  rw [← b,← LinearMap.comp_apply (P₀.eval i) T,← a]
  apply L.eventual
  filter_upwards [e] with t ht
  rw [LinearMap.comp_apply,ht]

theorem MeanInsertion.fix_sum (L : FinitePart) (T : Module.End ℂ V)
    (k : T s = s) (e : ∀ᶠ t in atTop, ∀ v, T (M.coeff t v) = M.coeff t (T v)) :
    T (Φ.part L ()) = Φ.part L () := by
  apply Φ.fixed_sum
  filter_upwards [e,M.scalar] with t ht hs
  have g := ht s
  rw [k,hs,map_smul] at g
  linear_combination (norm := module) (1/2:ℂ) • g

include M in
theorem MeanInsertion.fixed (k : InvariantScalar P s) (L : FinitePart) :
    InvariantScalar P (Φ.part L ()) :=
  ⟨M.fix_sum L _ k.even M.parity,
    fun g => M.fix_sum L _ (k.fixed g) (M.rotate.mono fun _ h => h g)⟩

#print axioms XuGap.AngularWord.fixed_sum
#print axioms XuGap.MeanInsertion.fix_sum
#print axioms XuGap.MeanInsertion.fixed

end XuGap
