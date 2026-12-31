import LatticeGap.Checks.Color
import LatticeDag.Symmetry
import TotalJets.Directional

/-! # Infinitesimal SU(2) color rotations -/

noncomputable section
namespace TotalJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
variable {c a b : Fin 3}

/-! Three one-parameter subgroups with the microscopic color normalization. -/

theorem quaternion (p q r s : ℝ) (h : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 = 1) :
    ∃ u : SU2, fundamental u = !![⟨p, q⟩, ⟨r, s⟩; ⟨-r, s⟩, ⟨p, -q⟩] := by
  apply XuGap.ActualSU2HaarU01.mat_surjective_special
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith
  apply Complex.ext <;> simp [Matrix.det_fin_two] <;> nlinarith

def axis (c a : Fin 3) (t : ℝ) : ℝ := if a = c then -Real.sin (t / 2) else 0

theorem rotor_exists (c : Fin 3) (t : ℝ) :
    ∃ u : SU2, ∀ a b, adjColor u a b =
      rotR (Real.cos (t / 2)) (axis c 2 t) (axis c 1 t) (axis c 0 t) a b := by
  obtain ⟨u,hu⟩ := quaternion (Real.cos (t / 2)) (axis c 2 t) (axis c 1 t) (axis c 0 t)
    (by fin_cases c <;> simp [axis])
  exact ⟨u,adj_rotR hu⟩

def rotor (c : Fin 3) (t : ℝ) : SU2 := (rotor_exists c t).choose

theorem rotor_entry (c : Fin 3) (t : ℝ) (a b : Fin 3) :
    adjColor (rotor c t) a b =
      rotR (Real.cos (t / 2)) (axis c 2 t) (axis c 1 t) (axis c 0 t) a b :=
  (rotor_exists c t).choose_spec a b

theorem rotor_zero (c a b : Fin 3) : adjColor (rotor c 0) a b = if a = b then 1 else 0 := by
  rw [rotor_entry]
  fin_cases a <;> fin_cases b <;> simp [rotR, axis]

theorem turn_zero (c : Fin 3) : turn (rotor c 0) = AlgHom.id ℂ Raw := by
  apply FreeAlgebra.hom_ext
  funext p
  simp [turn_ι, rotor_zero, ite_smul]

/-! The first variation of the literal adjoint matrix. -/

def skew (c : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![0,0,0;0,0,-1;0,1,0], !![0,0,1;0,0,0;-1,0,0], !![0,-1,0;1,0,0;0,0,0]] c

theorem skew_cross (u w : Fin 3 → ℂ) (a : Fin 3) :
    ∑ c, u c * ∑ b, (skew c a b : ℂ) * w b = cross u w a := by
  fin_cases a <;> simp [skew, cross, Fin.sum_univ_three] <;> ring

theorem rotation_entry (c a b : Fin 3) (t : ℝ) :
    adjColor (rotor c t) a b =
      (if a = b then if a = c then 1 else Real.cos t else 0) + Real.sin t * skew c a b := by
  have e : 2 * (t / 2) = t := by ring
  have s := Real.sin_two_mul (t / 2)
  have q := Real.cos_two_mul (t / 2)
  rw [e] at s q
  have h := Real.cos_sq_add_sin_sq (t / 2)
  rw [rotor_entry, q, s]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [skew, axis, rotR] <;> first | ring1 | linear_combination h | linear_combination -h

theorem rotation_slope (c a b : Fin 3) :
    HasDerivAt (fun t => adjColor (rotor c t) a b) (skew c a b) 0 := by
  have s := (Real.hasDerivAt_sin 0).mul_const (skew c a b)
  simp only [rotation_entry]
  split_ifs <;> first
    | simpa using (Real.hasDerivAt_cos 0).add s
    | simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add s

theorem rotation_smooth (c a b : Fin 3) :
    ContDiff ℝ ∞ (fun t => (adjColor (rotor c t) a b : ℂ)) := by
  refine Complex.ofRealCLM.contDiff.comp (f := fun t => adjColor (rotor c t) a b) ?_
  simp only [rotation_entry]
  split_ifs <;> refine ContDiff.add ?_ (Real.contDiff_sin.mul contDiff_const)
  · exact contDiff_const
  · exact Real.contDiff_cos
  exact contDiff_const

/-! Infinitesimal color cancellation for every invariant polynomial. -/

def spin (c : Fin 3) (p : Factor) : Raw :=
  ∑ b, (skew c p.2 b : ℂ) • FreeAlgebra.ι ℂ (p.1, b)

theorem turn_flow (c : Fin 3) (p : Factor) :
    Flow 0 1 (fun t : ℝ => turn (rotor c t) (FreeAlgebra.ι ℂ p)) (spin c p) := by
  simp only [turn_ι, spin]
  apply Flow.sum Finset.univ (fun b t => (adjColor (rotor c t) p.2 b : ℂ) •
    FreeAlgebra.ι ℂ (p.1,b)) (fun b => (skew c p.2 b : ℂ) • FreeAlgebra.ι ℂ (p.1,b))
  intro b _
  have d := Flow.atom (x := (0 : ℝ)) (v := 1) _ (FreeAlgebra.ι ℂ (p.1, b))
    (rotation_smooth c p.2 b)
  rw [fderiv_deriv, (rotation_slope c p.2 b).ofReal_comp.deriv] at d
  exact d

theorem cancels (c : Fin 3) (h : ∀ u, turn u P = P) : extend (spin c) P = 0 :=
  identity_flow (v := 1) (fun t => turn (rotor c t)) _ (turn_zero c) (turn_flow c) P
    (fun t => h (rotor c t))

def connection (u : Fin 3 → ℂ) (p : Factor) : Raw := ∑ c, u c • spin c p

theorem connection_eval (u : Fin 3 → ℂ) (P : Raw) :
    extend (connection u) P = ∑ c, u c • extend (spin c) P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp [extend_scalar]
  | grade1 p => simp only [extend_generator, connection]
  | add P Q h g => simp only [map_add, h, g, smul_add, Finset.sum_add_distrib]
  | mul P Q h g =>
    simp only [extend_mul, h, g, Finset.sum_mul, Finset.mul_sum, smul_add, Finset.sum_add_distrib,
      smul_mul_assoc, mul_smul_comm]

theorem connection_zero (u : Fin 3 → ℂ) (h : P ∈ polyDim n) :
    extend (connection u) P = 0 := by
  rw [connection_eval]
  exact Finset.sum_eq_zero fun c _ => by rw [cancels c h.2, smul_zero]

#print axioms TotalJets.quaternion
#print axioms TotalJets.axis
#print axioms TotalJets.rotor_exists
#print axioms TotalJets.rotor
#print axioms TotalJets.rotor_entry
#print axioms TotalJets.rotor_zero
#print axioms TotalJets.turn_zero
#print axioms TotalJets.skew
#print axioms TotalJets.skew_cross
#print axioms TotalJets.rotation_entry
#print axioms TotalJets.rotation_slope
#print axioms TotalJets.rotation_smooth
#print axioms TotalJets.spin
#print axioms TotalJets.turn_flow
#print axioms TotalJets.cancels
#print axioms TotalJets.connection
#print axioms TotalJets.connection_eval
#print axioms TotalJets.connection_zero

end TotalJets
end
