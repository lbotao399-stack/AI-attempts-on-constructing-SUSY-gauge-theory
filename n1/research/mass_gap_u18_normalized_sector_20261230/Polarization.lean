import PhysicalSector.RadialWave

/-! Complex null momentum in the literal axis order 0, 1, 2, 3.
The two curvature polarisations are wedges in its two null planes. -/
noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 Complex
namespace PhysicalSector

variable {R : Type} [CommRing R] [Algebra ℂ R]

def momentum (u v : Fin 2 → R) : Fin 4 → R :=
  ![algebraMap ℂ R I * (-u 0 * v 0 + u 1 * v 1), u 0 * v 0 + u 1 * v 1,
    algebraMap ℂ R I * (u 0 * v 1 + u 1 * v 0), u 0 * v 1 - u 1 * v 0]

def exteriorPair (p q : Fin 4 → R) (i j : Fin 4) : R :=
  p i * q j - p j * q i

def leftFlux (u : Fin 2 → R) : Fin 4 → Fin 4 → R :=
  exteriorPair (momentum u ![1,0]) (momentum u ![0,1])

def rightFlux (v : Fin 2 → R) : Fin 4 → Fin 4 → R :=
  exteriorPair (momentum ![1,0] v) (momentum ![0,1] v)

def leftSpin (u : Fin 2 → R) : Fin 4 → R := ![u 0,u 1,0,0]

def rightSpin (v : Fin 2 → R) : Fin 4 → R := ![0,0,v 0,v 1]

theorem polarized_pair (p q r : Fin 4 → ℂ) (a b : ℂ)
    (m : ∀ i, p i = a * q i + b * r i)
    (s : ∑ i, p i * q i = 0) (t : ∑ i, p i * r i = 0) :
    Polarized p (exteriorPair q r) := by
  refine ⟨fun i j => ?_, fun i j k => ?_, fun j => ?_⟩
  · unfold exteriorPair
    ring
  · rw [m i, m j, m k]
    unfold exteriorPair
    ring
  have e (i) : p i * exteriorPair q r i j = p i * q i * r j - p i * r i * q j := by
    unfold exteriorPair
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul,
    s, t, zero_mul, sub_self]

theorem null_left (u v w : Fin 2 → ℂ) :
    ∑ i, momentum u v i * momentum u w i = 0 := by
  simp only [Fin.sum_univ_four, momentum, Matrix.cons_val, Algebra.id.map_eq_id, RingHom.id_apply]
  simp_rw [mul_mul_mul_comm I _ I, I_mul_I]
  ring

theorem null_right (u v w : Fin 2 → ℂ) :
    ∑ i, momentum u v i * momentum w v i = 0 := by
  simp only [Fin.sum_univ_four, momentum, Matrix.cons_val, Algebra.id.map_eq_id, RingHom.id_apply]
  simp_rw [mul_mul_mul_comm I _ I, I_mul_I]
  ring

theorem polarized_left (u v : Fin 2 → ℂ) : Polarized (momentum u v) (leftFlux u) := by
  refine polarized_pair _ _ _ (v 0) (v 1) ?_ (null_left _ _ _) (null_left _ _ _)
  intro i
  fin_cases i <;> simp [momentum] <;> ring

theorem polarized_right (u v : Fin 2 → ℂ) : Polarized (momentum u v) (rightFlux v) := by
  refine polarized_pair _ _ _ (u 0) (u 1) ?_ (null_right _ _ _) (null_right _ _ _)
  intro i
  fin_cases i <;> simp [momentum] <;> ring

theorem dirac_left (u v : Fin 2 → ℂ) (α : Fin 4) :
    ∑ i, ∑ β, gammaSpin i α β * (leftSpin u β * momentum u v i) = 0 := by
  fin_cases α <;> simp [Fin.sum_univ_four, gammaSpin, leftSpin, momentum] <;>
    ring_nf <;> simp [I_sq]

theorem dirac_right (u v : Fin 2 → ℂ) (α : Fin 4) :
    ∑ i, ∑ β, gammaSpin i α β * (rightSpin v β * momentum u v i) = 0 := by
  fin_cases α <;> simp [Fin.sum_univ_four, gammaSpin, rightSpin, momentum] <;>
    ring_nf <;> simp [I_sq]

#print axioms PhysicalSector.momentum
#print axioms PhysicalSector.exteriorPair
#print axioms PhysicalSector.leftFlux
#print axioms PhysicalSector.rightFlux
#print axioms PhysicalSector.leftSpin
#print axioms PhysicalSector.rightSpin
#print axioms PhysicalSector.polarized_pair
#print axioms PhysicalSector.null_left
#print axioms PhysicalSector.null_right
#print axioms PhysicalSector.polarized_left
#print axioms PhysicalSector.polarized_right
#print axioms PhysicalSector.dirac_left
#print axioms PhysicalSector.dirac_right
end PhysicalSector
