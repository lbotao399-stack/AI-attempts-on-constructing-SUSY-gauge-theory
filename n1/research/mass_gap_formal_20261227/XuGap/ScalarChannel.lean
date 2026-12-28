import XuGap.LeftCasimir

/-!
# The scalar target and the projected odd source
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
  (h : R.Weights) (D : LeftCasimir P W)

structure InvariantScalar (P : PointParity R) (s : V) : Prop where
  even : P.sign s = s
  fixed : ∀ g, R.act g s = s

theorem InvariantScalar.sub (a : InvariantScalar P s) (b : InvariantScalar P l) (z : ℂ) :
    InvariantScalar P (s-z • l) := by
  constructor
  · rw [map_sub,map_smul,a.even,b.even]
  intro g
  rw [map_sub,map_smul,a.fixed,b.fixed]

theorem LeftCasimir.fix (e : InvariantScalar P s) : D.target h s = s := by
  have a : D.op s = (0:ℂ) • s := by rw [D.scalar _ e.fixed,zero_smul]
  have b : R.pull 1 s = (Real.exp 0:ℂ) • s := by
    rw [PointLorentz.pull,e.fixed,Real.exp_zero,Complex.ofReal_one,one_smul]
  simp only [LeftCasimir.target,LinearMap.comp_apply,LeftCasimir.left,PointLorentz.Weights.slice]
  rw [D.spectrum.fixes a,h.spectrum.fixes b,P.project_even e.even]

theorem LeftCasimir.half (s : V) (t : ℝ) :
    R.pull t (D.source h s) = (Real.exp (t*(1/2)):ℂ) • D.source h s := by
  have e : ∀ v, P.sign (R.pull t v) = R.pull t (P.sign v) :=
    fun v => (P.rotate _ v).symm
  simp only [LeftCasimir.source,LinearMap.comp_apply]
  rw [P.odd_commute _ e,h.full,map_smul]

theorem LeftCasimir.scalar_source (s : V) : W.act (D.source h s) = 0 :=
  D.trivial _ (D.zero h s)

#print axioms XuGap.InvariantScalar.sub
#print axioms XuGap.LeftCasimir.fix
#print axioms XuGap.LeftCasimir.half
#print axioms XuGap.LeftCasimir.scalar_source

end XuGap
