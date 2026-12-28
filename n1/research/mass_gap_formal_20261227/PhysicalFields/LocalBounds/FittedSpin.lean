import LocalBounds.FittedWord
import LocalBounds.BasisGradient
/-! Scalar and two-component test families. Test each of two
fixed columns on a finite basis before the null direction has
been chosen. The resulting single word is linear in that direction. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {z : Z} {poly : tensorOrbits A} {hz : direction z 0 = 1}

theorem Compose.fitted_scalar {T : I → ℝ → ℂ} (fit : localFit P T) :
    ∃ M : AngularWord P Unit, M.test () = T := by
  obtain ⟨m,d,X,h⟩ := fit_as_row fit
  exact ⟨⟨m,d,fun _ => X,fun _ => T,fun _ j => h j⟩,rfl⟩

theorem Compose.probe_add {T S : I → ℝ → ℂ} {X Y : ℝ → V}
    (h : probeFit P T X) (k : probeFit P S Y) :
    probeFit P (fun j t => T j t + S j t) (fun t => X t + Y t) := by
  intro j
  have d := (h j).add (k j)
  rw [zero_add] at d
  refine d.congr' (Eventually.of_forall fun t => ?_)
  simp only [map_add]
  abel_nf

theorem Compose.probe_scale {T : I → ℝ → ℂ} {X : ℝ → V}
    (r : ℂ) (h : probeFit P T X) :
    probeFit P (fun j t => r * T j t) (fun t => r • X t) := by
  intro j
  have d := (h j).const_smul r
  rw [smul_zero] at d
  refine d.congr' (Eventually.of_forall fun t => ?_)
  simp only [map_smul,smul_sub,smul_eq_mul,mul_sub]

abbrev Compose.modeTests (I B : Type) [AddCommGroup B] [Module ℂ B] :=
  I → ℝ → (B →ₗ[ℂ] ℂ)

def Compose.modeAt (T : modeTests I B) (b : B) (j : I) (t : ℝ) := T j t b

def Compose.spinAt (T S : modeTests I B) (u : B × Z) (j : I) (t : ℝ) :=
  u.2.1 * T j t u.1 + u.2.2 * S j t u.1

theorem Compose.basis_all {T : modeTests I B} (a : basisFit P T) (b : B) :
    localFit P (modeAt T b) := by
  obtain ⟨M,h⟩ := fitted_linear T a
  refine ⟨M.localSum b,word_image M b,?_⟩
  have p := word_fit M b
  rw [h] at p
  exact p

theorem Compose.fitted_spin {T S : modeTests I B} (a : basisFit P T) (b : basisFit P S) :
    ∃ M : AngularWord P (B × Z), M.test = spinAt T S ∧ angularBasis M := by
  let D : modeTests I (B × B) := fun j t => (T j t).coprod (S j t)
  have fit : basisFit P D := by
    intro i
    let u := Module.finBasis ℂ (B × B) i
    obtain ⟨X,e,h⟩ := basis_all a u.1
    obtain ⟨Y,f,k⟩ := basis_all b u.2
    exact ⟨_,fixed_image_add e f,probe_add h k⟩
  obtain ⟨N,hN⟩ := fitted_linear D fit
  let M := pullWord N (fun u : B × Z => (u.2.1 • u.1,u.2.2 • u.1))
  have eq : M.test = spinAt T S := by
    funext u j t
    change N.test (u.2.1 • u.1,u.2.2 • u.1) j t = _
    rw [hN]
    change T j t (u.2.1 • u.1) + S j t (u.2.2 • u.1) = _
    rw [map_smul,map_smul]
    rfl
  refine ⟨M,eq,?_⟩
  intro u j z
  exact Eventually.of_forall fun t => by simp [eq,spinAt,UniformGradient.north,UniformGradient.south]

#print axioms XuGap.Compose.fitted_scalar
#print axioms XuGap.Compose.probe_add
#print axioms XuGap.Compose.probe_scale
#print axioms XuGap.Compose.basis_all
#print axioms XuGap.Compose.fitted_spin
end XuGap
