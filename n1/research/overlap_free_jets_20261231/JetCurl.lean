import JetAt

/-!
# Polynomial radial potentials for each on-shell curvature component
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

def arm (p : Point) (d : Bool) (ν : Fin 4) : Direction := fun i => strength p d i ν

def vectorWave (p : Point) (d : Bool) (n : ℕ) (v : Colour) : Configuration :=
  fun ν x => (phase (arm p d ν) x * (phase (ray p) x)^n) • v

theorem vector_smooth (p : Point) (d : Bool) (n : ℕ) (v : Colour) (ν : Fin 4) :
    ContDiff ℝ ∞ (vectorWave p d n v ν) := by
  rw [contDiff_pi]
  intro i
  exact ((phase (arm p d ν)).contDiff.mul ((phase (ray p)).contDiff.pow n)).mul contDiff_const

theorem radial_identity (p : Point) (d : Bool) (x : R4) :
    ∑ ν, (x ν : ℂ) * phase (arm p d ν) x = 0 := by
  let a (i j : Fin 4) := (x i : ℂ) * (strength p d j i * (x j : ℂ))
  have h (i j) : a i j = -a j i := by
    unfold a; rw [strength_anti p d j i]; ring
  simp only [phase_value,arm,Finset.mul_sum]
  change ∑ i, ∑ j, a i j = 0
  have k : (∑ i, ∑ j, a i j) = -(∑ i, ∑ j, a i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h j i
  exact (mul_eq_zero.mp (show (2:ℂ) * (∑ i, ∑ j, a i j) = 0 by
    rw [two_mul];exact eq_neg_iff_add_eq_zero.mp k)).resolve_left (by norm_num)

theorem closed_contraction (p : Point) (d : Bool) (x : R4) (ρ σ : Fin 4) :
    phase (arm p d σ) x * ray p ρ - phase (arm p d ρ) x * ray p σ =
    phase (ray p) x * strength p d ρ σ := by
  simp only [phase_value,arm,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm (ray p i),← strength_closed p d i ρ σ]
  ring

theorem vector_derivative (p : Point) (d : Bool) (n : ℕ) (v : Colour) (ρ σ : Fin 4) (x : R4) :
    partialD ρ (vectorWave p d n v σ) x =
    (phase (arm p d σ) x * (n * (phase (ray p) x)^(n-1) * ray p ρ) +
      (phase (ray p) x)^n * strength p d ρ σ) • v := by
  unfold vectorWave
  rw [partial_value ρ _ ((phase _).contDiff.mul ((phase _).contDiff.pow n)),
    partial_product _ _ _ (phase _).contDiff ((phase _).contDiff.pow n),
    partial_phase,partial_power]
  rfl

theorem vector_curl (p : Point) (d : Bool) (n : ℕ) (v : Colour) (ρ σ : Fin 4) :
    exteriorD (vectorWave p d n v) ρ σ =
      (((n : ℂ) + 2) * strength p d ρ σ) • mono (ray p) n v := by
  funext x
  simp only [exteriorD,vector_derivative,Pi.smul_apply,mono,← sub_smul,smul_smul]
  rw [strength_anti p d σ ρ]
  congr 1
  have a : (n:ℂ) * (phase (ray p) x)^(n-1) * phase (ray p) x = n * (phase (ray p) x)^n := by
    cases n <;> simp [pow_succ,mul_assoc]
  linear_combination
    ((n:ℂ) * (phase (ray p) x)^(n-1)) * closed_contraction p d x ρ σ +
      strength p d ρ σ * a

#print axioms LinearJets.arm
#print axioms LinearJets.vectorWave
#print axioms LinearJets.vector_smooth
#print axioms LinearJets.radial_identity
#print axioms LinearJets.closed_contraction
#print axioms LinearJets.vector_derivative
#print axioms LinearJets.vector_curl
end LinearJets
