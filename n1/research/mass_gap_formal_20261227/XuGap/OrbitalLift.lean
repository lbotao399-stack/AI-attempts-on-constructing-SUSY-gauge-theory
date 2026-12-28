import XuGap.TransverseBoost

/-!
# The finite angular representation of physical boosts

Match the Cartesian matrices after multiplying time by minus i.
All continuation data live on the finite mode space and the
four-dimensional position space.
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

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw} [Fintype α]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {A : AngleModes ρ G E}

def HarmonicPath.cartesian (D : HarmonicPath A) :=
  ∀ (t : ℝ) j (w : Momentum),
    (∑ k, D.xyz (t:ℂ) j k * (wickHalf 0 k * (w k:ℂ))) =
    wickHalf 0 j * ((D.realTurn t).rot w j:ℂ)

structure OrbitalLift (A : AngleModes ρ G E) (B : SpinKinematics Z.action) where
  T : Λ → Module.End ℂ E
  path : ∀ {u}, RestAxes B u → HarmonicPath A
  cartesian : ∀ {u} (r : RestAxes B u), (path r).cartesian
  continueModes : ∀ {u} (r : RestAxes B u) (t : ℝ),
    (path r).T (t * Complex.I) = T (r.returnBoost t)
  continueVector : ∀ {u} (r : RestAxes B u) (t : ℝ),
    (path r).xyz (t * Complex.I) = Z.action.positionEntry (r.returnBoost t)

variable (D : OrbitalLift A B)

theorem OrbitalLift.shift (f : E) (j : Fin 4) (t : ℝ) :
    (∑ k, Z.action.positionEntry (r.returnBoost t) j k •
      modeLift (D.T (r.returnBoost t)) (A.shift f k)) = A.shift (D.T (r.returnBoost t) f) j := by
  rw [← D.continueModes,← D.continueVector]
  exact (D.path r).shift f _ _

theorem wickHalf_zero (j : Fin 4) : wickHalf 0 j ≠ 0 := by
  by_cases h : j = 0 <;> simp [wickHalf,h,mul_ne_zero]

theorem wickHalf_spatial (ht : w 0 = 0) (j : Fin 4) :
    wickHalf 0 j * (w j:ℂ) = (1/2:ℂ) * (w j:ℂ) := by
  by_cases h : j = 0
  · subst j
    rw [ht,Complex.ofReal_zero,mul_zero,mul_zero]
  simp [wickHalf,h]

omit [FiniteDimensional ℂ E] in
theorem OrbitalLift.physical_entry (ht : w 0 = 0) (hp : ⟪w,spinRay u⟫_ℝ = 0)
    (t : ℝ) (j : Fin 4) :
    (∑ k, (D.path r).xyz (t * Complex.I) j k * (wickHalf 0 k * (w k:ℂ))) =
      wickHalf 0 j * (w j:ℂ) := by
  simp_rw [D.continueVector,wickHalf_spatial ht,mul_left_comm _ (1/2:ℂ),
    ← Finset.mul_sum,Z.action.position_read,r.return_fixed ht hp]

#print axioms XuGap.OrbitalLift.shift
#print axioms XuGap.wickHalf_zero
#print axioms XuGap.wickHalf_spatial
#print axioms XuGap.OrbitalLift.physical_entry

end XuGap
