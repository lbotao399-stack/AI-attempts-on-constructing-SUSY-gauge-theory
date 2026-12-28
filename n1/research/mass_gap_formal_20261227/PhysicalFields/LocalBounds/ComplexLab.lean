import LocalBounds.EntireFields
/-! Continue the actual finite tensor representation in rapidity.
There is no continuation of Hilbert space vectors or products. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {A : SL2 →* (V ≃ₗ[ℂ] V)}
    {x y : V} {f g : ℂ → V} {z : Z}

theorem Compose.entire_exponent (d : ℂ) :
    Differentiable ℂ (fun u => Complex.exp (u*d)) :=
  (differentiable_id.mul_const d).cexp

theorem Compose.entire_orbit (poly : tensorOrbits A) (hz : direction z 0 = 1) (x : V) :
    ∃ F : ℂ → V, entireFields F ∧ ∀ t : ℝ, F t = A (labBoost z t) x := by
  obtain ⟨s,a,e,eigen⟩ := lab_spectrum poly hz x
  refine ⟨fun u => ∑ k ∈ s, Complex.exp (u*k) • a k,
    entire_sum s (fun k u => Complex.exp (u*k) • a k)
      (fun k => entire_mul (entire_exponent _) (entire_const _)),?_⟩
  intro t
  conv_rhs => rw [e,map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [eigen k hk,Complex.ofReal_exp,Complex.ofReal_mul]

def Compose.complexLab (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (u : ℂ) : Module.End ℂ V where
  toFun x := (entire_orbit poly hz x).choose u
  map_add' x y := entire_unique (entire_orbit poly hz (x+y)).choose_spec.1
    (entire_add (entire_orbit poly hz x).choose_spec.1 (entire_orbit poly hz y).choose_spec.1)
    (fun t => by rw [(entire_orbit poly hz (x+y)).choose_spec.2,
      (entire_orbit poly hz x).choose_spec.2,(entire_orbit poly hz y).choose_spec.2,map_add]) u
  map_smul' c x := entire_unique (entire_orbit poly hz (c • x)).choose_spec.1
    (entire_mul (differentiable_const c) (entire_orbit poly hz x).choose_spec.1)
    (fun t => by rw [(entire_orbit poly hz (c • x)).choose_spec.2,
      (entire_orbit poly hz x).choose_spec.2,map_smul]) u

theorem Compose.complex_lab_entire (poly : tensorOrbits A) (hz : direction z 0 = 1) (x : V) :
    entireFields (fun u => complexLab poly hz u x) :=
  (entire_orbit poly hz x).choose_spec.1

theorem Compose.complex_lab_real (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (t : ℝ) (x : V) : complexLab poly hz t x = A (labBoost z t) x :=
  (entire_orbit poly hz x).choose_spec.2 t

theorem Compose.complex_lab_zero (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (x : V) : complexLab poly hz 0 x = x := by
  rw [← Complex.ofReal_zero,complex_lab_real,lab_boost_zero hz,map_one]
  rfl

theorem Compose.entire_shift (a : entireFields f) (s : ℂ) :
    entireFields (fun u => f (u+s)) :=
  fun l => (a l).comp (differentiable_id.add_const s)

theorem Compose.complex_lab_add (poly : tensorOrbits A) (hz : direction z 0 = 1)
    (u v : ℂ) (x : V) :
    complexLab poly hz (u+v) x = complexLab poly hz u (complexLab poly hz v x) := by
  have h (s : ℝ) (t : ℂ) :
      complexLab poly hz (t+s) x = complexLab poly hz t (complexLab poly hz s x) := by
    refine entire_unique (entire_shift (complex_lab_entire poly hz x) s)
      (complex_lab_entire poly hz _) ?_ t
    intro a
    rw [← Complex.ofReal_add,complex_lab_real,complex_lab_real,complex_lab_real,
      lab_boost_add hz,map_mul,LinearEquiv.mul_apply]
  rw [add_comm u v]
  refine entire_unique (entire_shift (complex_lab_entire poly hz x) u)
    (entire_map (complexLab poly hz u) (complex_lab_entire poly hz x)) ?_ v
  intro a
  rw [add_comm,h]

#print axioms XuGap.Compose.entire_exponent
#print axioms XuGap.Compose.entire_orbit
#print axioms XuGap.Compose.complex_lab_entire
#print axioms XuGap.Compose.complex_lab_real
#print axioms XuGap.Compose.complex_lab_zero
#print axioms XuGap.Compose.entire_shift
#print axioms XuGap.Compose.complex_lab_add
end XuGap
