import SelectedSector.Gradient

/-! The separated Ward readings and Wilson word on one transverse ray.
All data precede the choice of a root of the scalar square. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar}
variable {Ω E₀ E₁ T : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    {τ : ℕ → ℝ} {hτ : Tendsto τ atTop atTop}
variable {X : Radial N O P R I τ Ω E₀ E₁ T} {u : WeylPair} {hu : spinRay u 0 = 1}
    {x : Spatial} {E' W' I' : Type} [AddCommGroup E'] [Module ℂ E']
    [AddCommGroup W'] [Module ℂ W']

structure Ray (X : Radial N O P R I τ Ω E₀ E₁ T) (hu : spinRay u 0 = 1)
    (x : Spatial) (E' W' I' : Type) [AddCommGroup E'] [Module ℂ E']
    [AddCommGroup W'] [Module ℂ W'] where
  tests : RotationTests E'
  φ : E' →ₗ[ℂ] N.Space Z →ₗ[ℂ] W'
  shell : RotationShell ((O.multiplet N).rotationFields hu) tests φ I'
  cartan : (O.multiplet N).cartan shell
  shiftQ : T → T
  shiftP : Fin 2 → T → T
  moveQ : ∀ j y, X.p.eval j (((O.multiplet N).rotationFields hu).q y) =
    X.p.eval (shiftQ j) y
  moveP : ∀ i j y, X.p.eval j (((O.multiplet N).rotationFields hu).p i y) =
    X.p.eval (shiftP i j) y
  first : ∀ i j, X.U.test (conj u) i (shiftQ j) =ᶠ[atTop] X.Φ.test () (shiftP i j)
  angular : AngularMotion X.space X.first (conj u)
    (((O.multiplet N).rotationFields hu).along u) ((O.multiplet N).rotationFields hu).q
  stabilizer : AngularStabilizer angular
    ((O.multiplet N).pointBoost hu ((O.multiplet N).rotation_slot hu) (O.finite N)) X.w
  shared : (N.chart Z).sharedRay (X.U.word (conj u)) angular.U
    (X.space.ev X.w) x (N.phi Z) u
  word : WilsonWord (H →L[ℂ] H)
  m : ℕ
  expansion : WilsonAlong S m word
    ((N.chart Z).logM x (N.phi Z) ((N.fields Z).rayCurrent u)
      ((N.fields Z).oneForm (spaceVector x) (conj u))
      ((N.fields Z).movingPrimitive (spaceVector x) u (spinPartner (conj u))
        (O.lift N (dottedQuartic u))))

def Ray.lift (a : Ray X hu x E' W' I') (hτ : Tendsto τ atTop atTop)
    (h : NeutralAction M I neutral) {v : ℂ} (e : v^2 = ξ) :
    TensorCollisionRay (X.collision hτ h e) hu (O.finite N) x (N.phi Z) E' W' I' where
  T := a.tests
  φ := a.φ
  shell := a.shell
  cartan := a.cartan
  descent := ⟨a.shiftQ,a.shiftP,a.moveQ,a.moveP,a.first⟩
  angular := a.angular
  stabilizer := a.stabilizer
  shared := a.shared
  M := a.word
  m := a.m
  expansion := a.expansion

#print axioms XuGap.SelectedSector.Ray
#print axioms XuGap.SelectedSector.Ray.lift
end XuGap.SelectedSector
