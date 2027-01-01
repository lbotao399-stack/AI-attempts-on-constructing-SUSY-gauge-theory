import LatticeSymm.Names
import LatticeSymm.Test

/-! Test the two columns on radial potentials and four independent gluino
coefficients. An element of the actual free null space passes every test. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm

def observe (a b : Fin 4) : Label →ₗ[ℂ] Smooth.Grassmann 4 :=
  (test a b).eval.comp labels.subtype

theorem observed_zero {V : Label} (h : V ∈ freeNull) (a b : Fin 4) : observe a b V = 0 := by
  unfold freeNull at h
  exact (Submodule.mem_iInf _).mp h ⟨test a b, test_free a b⟩

def basis (i : Fin 4) : Smooth.Grassmann 4 :=
  ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ) : Fin 4 → ℂ)

def blade (a b μ ν : Fin 4) : ℂ :=
  2 * (delta μ a * delta ν b - delta μ b * delta ν a)

theorem observed_pair (a b μ ν i : Fin 4) : observe a b (pair μ ν i) = blade a b μ ν • basis i := by
  change (test a b).eval (pair μ ν i).1 = _
  rw [pair_value, basis, ← map_smul]
  apply congrArg (ExteriorAlgebra.ι ℂ (M := Fin 4 → ℂ))
  funext k
  simp only [test_field, blade]
  simp [test, Pi.single_apply, eq_comm, ite_and, mul_ite]

theorem observed_plane (a b μ ν τ i : Fin 4) :
    observe a b (plane τ μ ν i) =
      blade a b μ ν • act (gammaSpin μ * gammaSpin ν * gammaSpin τ) basis i := by
  simp only [plane, act_map, observed_pair, act_weights, act_mul]

theorem observed_T (a b ν i : Fin 4) : observe a b (currentT ν i) =
    (2 : ℂ) • (delta ν a • act (gammaSpin b) basis i - delta ν b • act (gammaSpin a) basis i) := by
  simp only [currentT, map_sum, act_map, observed_pair, act_weights]
  simp only [blade, mul_smul, sub_smul,
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  simp [delta, ite_smul]

theorem observed_S (a b ν i : Fin 4) : observe a b (currentS ν i) =
    act (gammaSpin a * gammaSpin b * gammaSpin ν) basis i -
    act (gammaSpin b * gammaSpin a * gammaSpin ν) basis i := by
  simp only [currentS, map_smul, map_sum, observed_plane, blade, mul_smul,
    sub_smul, ← Finset.smul_sum, Finset.sum_sub_distrib]
  simp [delta, ite_smul, smul_smul]

end LatticeSymm

#print axioms LatticeSymm.observed_zero
#print axioms LatticeSymm.observed_pair
#print axioms LatticeSymm.observed_plane
#print axioms LatticeSymm.observed_T
#print axioms LatticeSymm.observed_S
