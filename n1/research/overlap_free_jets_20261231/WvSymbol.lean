import RnkProbe

/-!
# Weyl symbols for the lattice gamma matrices and the two curvature helicities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel SourcedLimits Module
namespace LinearJets

open Complex
abbrev Weyl := Spin × Spin

def momentum : Fin 4 → Spin :=
  ![(-I) • (μ 0 * μb 0 - μ 1 * μb 1), μ 0 * μb 0 + μ 1 * μb 1,
    I • (μ 1 * μb 0 + μ 0 * μb 1), μ 0 * μb 1 - μ 1 * μb 0]

def spinor : Fin 4 → Weyl :=
  ![(μ 0,0),(μ 1,0),(0,μb 0),(0,μb 1)]

def left (i j : Fin 2) : Weyl := (μ i * μ j,0)
def right (i j : Fin 2) : Weyl := (0,μb i * μb j)

def curvatureSymbol : Fin 4 → Fin 4 → Weyl :=
  let u := left 0 0 + left 1 1
  let v := right 0 0 + right 1 1
  let w := left 0 0 - left 1 1
  let z := right 0 0 - right 1 1
  let a := (-2 * I) • (left 0 1 + right 0 1)
  let b := u + v
  let c := (-I) • (w - z)
  let d := I • (w + z)
  let e := u - v
  let f := (2 * I) • (left 0 1 - right 0 1)
  ![![0,a,b,c],![-a,0,d,e],![-b,-d,0,f],![-c,-e,-f,0]]

def multiply (p : Spin) : Weyl →ₗ[ℂ] Weyl :=
  (LinearMap.mulLeft ℂ p).prodMap (LinearMap.mulLeft ℂ p)

def moment (ds : List (Fin 4)) : Spin := (ds.map momentum).prod

def embedColour (a : Fin 3) : Weyl →ₗ[ℂ] Lett := LinearMap.single ℂ (fun _ : Fin 3 => Weyl) a

def onFactor : Factor → Alg
  | (.gluino ds α, a) => od (embedColour a (multiply (moment ds) (spinor α)))
  | (.curv ds ρ σ, a) => ev (embedColour a (multiply (moment ds) (curvatureSymbol ρ σ)))

def symbol : Raw →ₐ[ℂ] Alg := FreeAlgebra.lift ℂ onFactor

def generated (even : Bool) (r : ℕ) : Submodule ℂ Weyl :=
  Submodule.span ℂ {x | ∃ (ds : List (Fin 4)) (ρ σ : Fin 4), ds.length = r ∧
    x = multiply (moment ds) (if even then curvatureSymbol ρ σ else spinor ρ)}

theorem generated_step {e : Bool} {r : ℕ} (ν : Fin 4) {x : Weyl}
    (hx : x ∈ generated e r) : multiply (momentum ν) x ∈ generated e (r + 1) := by
  refine Submodule.span_induction (p := fun x _ => multiply (momentum ν) x ∈ generated e (r+1))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨ds,ρ,σ,hr,rfl⟩
    apply Submodule.subset_span
    refine ⟨ν :: ds,ρ,σ,by simp [hr],?_⟩
    ext <;> simp [multiply,moment,mul_assoc]
  · change multiply (momentum ν) 0 ∈ generated e (r+1);rw [map_zero];exact zero_mem _
  · intro x y _ _ a b
    change multiply (momentum ν) (x + y) ∈ generated e (r+1)
    rw [map_add];exact add_mem a b
  · intro c x _ h
    change multiply (momentum ν) (c • x) ∈ generated e (r+1)
    rw [map_smul];exact Submodule.smul_mem _ _ h

#print axioms LinearJets.Weyl
#print axioms LinearJets.momentum
#print axioms LinearJets.spinor
#print axioms LinearJets.left
#print axioms LinearJets.right
#print axioms LinearJets.curvatureSymbol
#print axioms LinearJets.multiply
#print axioms LinearJets.moment
#print axioms LinearJets.embedColour
#print axioms LinearJets.onFactor
#print axioms LinearJets.symbol
#print axioms LinearJets.generated
#print axioms LinearJets.generated_step
end LinearJets
