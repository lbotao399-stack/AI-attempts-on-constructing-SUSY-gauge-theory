import ArcWilson

/-!
# The angular gradient and the even word on physical test rows

The gradient shares every arc weight across all dotted directions.
The second primitive uses the actual rotated quartic field.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    {D : SphereModes A} {z : Z} {R : SpinSlots 1 5 →ₗ[ℂ] V}

def first_integral (C : MultipletChart Z₀ F) (φ : V)
    (a : SphereArc) (z : Z) (d t : ℝ) := arc_first C φ d a t z

def second_integral (C : MultipletChart Z₀ F) (R : SpinSlots 1 5 →ₗ[ℂ] V) (φ : V)
    (z : Z) (a : SphereArc) (_ : Unit) (d t : ℝ) :=
  ∫ s in (0:ℝ)..1, arc_M C φ (components (bar z)) (components (perp z))
    (R (dottedQuartic (components (bar z)))) d a t s

variable (N : ArcWilson C l true (first_integral C φ))
    (M : ArcWilson C l false (second_integral C R φ z))
    (D : SphereModes A) (faith : band_separation C l)

def first_word (N : ArcWilson C l true (first_integral C φ))
    (D : SphereModes A) (faith : band_separation C l) :
    AngularWord (band_tests C l faith) (A × Z) where
  n := N.n
  c := N.c
  field p := N.coefficient D p.1 p.2
  test p j t := read_N C φ D p.1 j t p.2
  rem p j := by
    have k := N.truncation D p.1 p.2 j
    simp only [read_N,SphereModes.sample_apply,LinearMap.sum_apply,LinearMap.smul_apply]
    simp only [SphereModes.sample_apply] at k
    exact k

def second_word (M : ArcWilson C l false (second_integral C R φ z))
    (D : SphereModes A) (faith : band_separation C l) :
    AngularWord (band_tests C l faith) A where
  n := M.n
  c := M.c
  field u := M.coefficient D u ()
  test u j t := read_M C R φ D z u j t
  rem u j := M.truncation D u () j

theorem second_even (u : A) (k : Fin (second_word M D faith).n) :
    SingleParity F false (l ((second_word M D faith).field u k)) :=
  M.graded D u () k

variable {S : DottedSpin Y Z} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure ArcGradient (C : MultipletChart Z₀ F) (φ : V) (l : Y →ₗ[ℂ] V)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  first : ArcWilson C l true (first_integral C φ)
  i : Y →ₗ[ℂ] E
  ray : Z → WilsonWord E
  lin : ℝ → Z →ₗ[ℂ] E
  radial : ∀ z t, 0 ≤ t → (ray z).field t = lin t z

def ArcGradient.gradient (K : ArcGradient C φ l E) (D : SphereModes A)
    (faith : band_separation C l) (S : DottedSpin Y Z) (v : Y) (w : Momentum) :
    UnitGradient D.expansion S (band_tests C l faith) E where
  w := w
  v := v
  i := K.i
  N := first_word K.first D faith
  L := read_N C φ D
  hL _ _ _ := .rfl
  ray := K.ray
  lin := K.lin
  hlin := K.radial

theorem angular_reading (K : ArcGradient C φ l E) (S : DottedSpin Y Z)
    (fp : FinitePart) (v : Y) (w : Momentum) (j : BandTest H) (z : Z) :
    band_eval C l j ((K.gradient D faith S v w).angular fp z) =
      fp.value (fun t => read_N C φ D (D.ev w) j t z) := by
  change (band_tests C l faith).eval j
    ((first_word K.first D faith).part fp (D.expansion.lift w,z)) = _
  rw [D.expansion_lift,← AngularWord.test_part]
  rfl

#print axioms XuGap.EnergyUnits.second_even
#print axioms XuGap.EnergyUnits.angular_reading
end EnergyUnits
end XuGap
