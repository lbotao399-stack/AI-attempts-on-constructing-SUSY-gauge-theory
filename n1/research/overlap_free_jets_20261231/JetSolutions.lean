import JetCurl

/-!
# Radial gauge, Maxwell and Dirac equations for every homogeneous profile
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01

theorem vector_solution (p : Point) (d : Bool) (n : ℕ) (v : Colour) :
    solution true (vectorWave p d n v) := by
  refine ⟨vector_smooth p d n v,?_⟩
  change potential _
  constructor
  · intro x
    simp only [vectorWave,smul_smul,← Finset.sum_smul,← mul_assoc,
      ← Finset.sum_mul,radial_identity,zero_mul,zero_smul]
  · intro σ x
    simp only [vector_curl,partial_smul _ (smooth_mono _ _ _),partial_mono,Pi.smul_apply,smul_smul]
    have e (i) : ((n : ℂ) + 2) * strength p d i σ * (n * ray p i) =
        ((n : ℂ) + 2) * n * (ray p i * strength p d i σ) := by ring
    simp only [e,← Finset.sum_smul,← Finset.mul_sum,strength_coclosed,mul_zero,zero_smul]

def fermion (p : Point) (d : Bool) (n : ℕ) (v : Colour) : Configuration :=
  fun α => polar p d α • mono (ray p) n v

theorem fermion_solution (p : Point) (d : Bool) (n : ℕ) (v : Colour) :
    solution false (fermion p d n v) := by
  refine ⟨fun α => (smooth_mono _ _ _).const_smul (polar p d α),?_⟩
  change spinSolution _
  intro α x
  simp only [fermion,partial_smul _ (smooth_mono _ _ _),partial_mono,Pi.smul_apply,smul_smul]
  have e (ν β) : gammaSpin ν α β * (polar p d β * (n * ray p ν)) =
      n * (gammaSpin ν α β * (ray p ν * polar p d β)) := by ring
  simp only [e,← Finset.sum_smul,← Finset.mul_sum,dirac_wave,mul_zero,zero_smul]

def basisVector (a : Fin 3) : Colour := Pi.single a 1

def testWave (w : Wave) (n : ℕ) (e : Bool) : Configuration :=
  if e then vectorWave w.1 w.2.2 n (basisVector w.2.1)
  else fermion w.1 w.2.2 n (basisVector w.2.1)

theorem test_solution (w : Wave) (n : ℕ) (e : Bool) : solution e (testWave w n e) := by
  cases e
  · exact fermion_solution _ _ _ _
  · exact vector_solution _ _ _ _

def multiplier (n : ℕ) (e : Bool) : ℂ :=
  if e then ((n : ℂ)+2) * n.factorial else n.factorial

theorem multiplier_ne (n : ℕ) (e : Bool) : multiplier n e ≠ 0 := by
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have a : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  cases e
  · exact h
  · exact mul_ne_zero a h

#print axioms LinearJets.vector_solution
#print axioms LinearJets.fermion
#print axioms LinearJets.fermion_solution
#print axioms LinearJets.basisVector
#print axioms LinearJets.testWave
#print axioms LinearJets.test_solution
#print axioms LinearJets.multiplier
#print axioms LinearJets.multiplier_ne
end LinearJets
