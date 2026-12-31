import FreeGaussianData
import LatticeDag.Symmetry

/-! Concrete classical tensor rotation before quotienting. The inverse
row is required because labels rotate against the moved point. -/
noncomputable section
open scoped BigOperators
open Matrix GoT LatticeGap
namespace LinearJets
namespace RadialGaussian

/-- Old lattice axes 0,1,2 are spatial, 3 is time. -/
def oldTm (μ : Fin 4) : M2 := tm (μ+1)

/-- Point rotation in old coordinates, from M↦A M Bᵀ.
The fixed basis dual is (oldTm μ)ᴴ / 2. -/
def pointRotation (A B : SL2) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun μ ν => (1/2 : ℂ) *
    Matrix.trace ((oldTm μ)ᴴ * A.1 * oldTm ν * B.1ᵀ)

def vectorRow (A B : SL2) : Matrix (Fin 4) (Fin 4) ℂ :=
  pointRotation A⁻¹ B⁻¹

/-- Dirac point matrix D=diag(A,(Bᵀ)⁻¹), hence inverse field row
D⁻¹=diag(A⁻¹,Bᵀ). This is in literal old C convention. -/
def spinRow (A B : SL2) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(A⁻¹).1 0 0,(A⁻¹).1 0 1,0,0;
     (A⁻¹).1 1 0,(A⁻¹).1 1 1,0,0;
     0,0,B.1 0 0,B.1 1 0;
     0,0,B.1 0 1,B.1 1 1]

def derivativeWeight (A B : SL2) (ds : List (Fin 4))
    (v : Fin ds.length → Fin 4) : ℂ :=
  ∏ i, vectorRow A B (ds.get i) (v i)

def rotateFactor (A B : SL2) : Factor → Raw
  | (.curv ds ρ σ,a) =>
      ∑ v : Fin ds.length → Fin 4, ∑ ρ' : Fin 4, ∑ σ' : Fin 4,
        (derivativeWeight A B ds v * vectorRow A B ρ ρ' *
          vectorRow A B σ σ') •
        FreeAlgebra.ι ℂ (.curv (List.ofFn v) ρ' σ',a)
  | (.gluino ds α,a) =>
      ∑ v : Fin ds.length → Fin 4, ∑ β : Fin 4,
        (derivativeWeight A B ds v * spinRow A B α β) •
        FreeAlgebra.ι ℂ (.gluino (List.ofFn v) β,a)

def rotateRaw (A B : SL2) : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ (rotateFactor A B)

/-- Exact native old reflection already descends the classical quotient. -/
def starLabel : Label →ₛₗ[starRingEnd ℂ] Label :=
  LatticeDag.Symmetry.lrefl 3

theorem star_dim {n : ℕ} {V : Label} (h : V ∈ Label.dim n) :
    starLabel V ∈ Label.dim n :=
  LatticeDag.Symmetry.lrefl_dim 3 h

theorem star_twice (V : Label) : starLabel (starLabel V) = V :=
  LatticeDag.Symmetry.lrefl_lrefl 3 V

#print axioms LinearJets.RadialGaussian.pointRotation
#print axioms LinearJets.RadialGaussian.spinRow
#print axioms LinearJets.RadialGaussian.rotateRaw
#print axioms LinearJets.RadialGaussian.star_dim
#print axioms LinearJets.RadialGaussian.star_twice
end RadialGaussian
end LinearJets
