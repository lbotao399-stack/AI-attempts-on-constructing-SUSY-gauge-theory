import PhysicalSector.JetSymbols

/-! One-factor symbols at fixed weight and statistics. Differentiating
an original factor multiplies both entries by the same momentum. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

def bosonic : Letter → Bool
  | .curv _ _ _ => true
  | .gluino _ _ => false

def factorPair (l : Letter) := gaugePair l + weylPair l

def polarImage (q : Bool) (n : ℕ) : Submodule ℂ (Spin × Spin) :=
  Submodule.span ℂ {z | ∃ l : Letter, bosonic l = q ∧ l.weight = n ∧ z = factorPair l}

theorem polar_letter (l : Letter) : factorPair l ∈ polarImage (bosonic l) l.weight :=
  Submodule.subset_span ⟨l,rfl,rfl,rfl⟩

def multiplyPair (p : Spin) : Spin × Spin →ₗ[ℂ] Spin × Spin :=
  (LinearMap.mulLeft ℂ p).prodMap (LinearMap.mulLeft ℂ p)

theorem multiplyPair_apply (p : Spin) (z : Spin × Spin) :
    multiplyPair p z = (p * z.1, p * z.2) := rfl

theorem derivative_pair (i : Fin 4) (l : Letter) :
    multiplyPair (momentum μ μb i) (factorPair l) = factorPair (l.der i) := by
  cases l <;> simp [multiplyPair_apply, Letter.der, factorPair, gaugePair, weylPair,
    momentumWord, mul_left_comm]

theorem polar_derivative {q : Bool} {n : ℕ} {z : Spin × Spin} (hz : z ∈ polarImage q n)
    (i : Fin 4) : multiplyPair (momentum μ μb i) z ∈ polarImage q (n+2) := by
  induction hz using Submodule.span_induction with
  | mem p h =>
    obtain ⟨l, rfl, rfl, rfl⟩ := h
    rw [derivative_pair]
    refine Submodule.subset_span ⟨l.der i, ?_, ?_, rfl⟩
    · cases l <;> rfl
    cases l <;> simp [Letter.weight, Letter.der] <;> omega
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hi hj => rw [map_add]; exact add_mem hi hj
  | smul c _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi

theorem pair_combination (p r : Spin) (c d : ℂ) (z : Spin × Spin) :
    multiplyPair (c • p + d • r) z =
      c • multiplyPair p z + d • multiplyPair r z := by
  simp [multiplyPair_apply, add_mul, smul_mul_assoc]

theorem momentum_inverse (i j : Fin 2) :
    ∃ (c d : ℂ) (k l : Fin 4), μ i * μb j = c • momentum μ μb k + d • momentum μ μb l := by
  fin_cases i <;> fin_cases j
  refine ⟨Complex.I / 2, 1 / 2, 0, 1, ?_⟩
  rotate_left
  refine ⟨-Complex.I / 2, 1 / 2, 2, 3, ?_⟩
  rotate_left
  refine ⟨-Complex.I / 2, -1 / 2, 2, 3, ?_⟩
  rotate_left
  refine ⟨-Complex.I / 2, 1 / 2, 0, 1, ?_⟩
  all_goals
    apply MvPolynomial.funext
    intro x
    change spinAt x _ = spinAt x _
    simp only [map_add, map_smul, map_mul, spin_momentum]
    simp [momentum, Function.comp_apply]
    ring_nf
    simp [Complex.I_sq]
    ring

theorem polar_raise {q : Bool} {n : ℕ} {z : Spin × Spin} (hz : z ∈ polarImage q n)
    (i j : Fin 2) : multiplyPair (μ i * μb j) z ∈ polarImage q (n+2) := by
  obtain ⟨c,d,k,l,e⟩ := momentum_inverse i j
  rw [e, pair_combination]
  exact add_mem (Submodule.smul_mem _ _ (polar_derivative hz k))
    (Submodule.smul_mem _ _ (polar_derivative hz l))

#print axioms PhysicalSector.bosonic
#print axioms PhysicalSector.factorPair
#print axioms PhysicalSector.polarImage
#print axioms PhysicalSector.polar_letter
#print axioms PhysicalSector.multiplyPair
#print axioms PhysicalSector.multiplyPair_apply
#print axioms PhysicalSector.derivative_pair
#print axioms PhysicalSector.polar_derivative
#print axioms PhysicalSector.pair_combination
#print axioms PhysicalSector.momentum_inverse
#print axioms PhysicalSector.polar_raise
end PhysicalSector
