import XuGap.ProbeTranslation

/-!
# The four odd variations suffice on separated probes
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

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}

structure FourProbes (P : PointParity R) (P₀ : Separated I V)
    (L : I → ℝ → SpherePair V) where
  sum : ProbeSum P₀ L
  undotted : ∀ j, ProbeTransfer P₀ L (F.Q j) P.sign
  dotted : ∀ j, ProbeTransfer P₀ L (F.bar j) P.sign

variable (b : FourProbes P P₀ L)

theorem PointParity.undotted_odd (P : PointParity R) (j : Fin 2) (v : V) :
    P.sign (F.Q j v) = - F.Q j (P.sign v) := by
  apply F.detects
  intro i p
  cases p <;> simp [P.test,F.hQ]

def FourProbes.deriv (i j : Fin 2) : ProbeTransfer P₀ L (F.deriv i j) 1 :=
  b.sum.translation (b.undotted i) (b.dotted j)
    (P.undotted_odd i) (P.odd j) P.invol (F.mixed i j)

def FourProbes.hook (i : Fin 2) (d : WeylPair) : ProbeTransfer P₀ L (F.rightHook.p i d) 1 :=
  b.sum.spin (b.deriv i) d

omit [MeasurableSpace Λ] in
theorem PointMultiplet.null_spin (F : PointMultiplet Z.fields.susy V τ) (u : WeylPair) :
    F.nullD u = spinEval u (fun i => F.rightHook.p i (conj u)) := by
  rw [PointMultiplet.nullD,Fin.sum_univ_two]
  rfl

def FourProbes.complete : ProbeWard P P₀ L where
  charge d := b.sum.spin b.dotted d
  translation := b.hook
  light u := by
    rw [F.null_spin]
    exact b.sum.spin (fun i => b.hook i (conj u)) u

#print axioms XuGap.PointParity.undotted_odd
#print axioms XuGap.PointMultiplet.null_spin

end XuGap
