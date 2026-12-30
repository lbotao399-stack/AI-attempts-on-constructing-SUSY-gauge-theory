import ChVClaim
import GoT.Lib.Spectral

/-!
# Bounded spectral insertions and Euclidean propagation in an ordered word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

def Realizes (B : T.U.BorelCalculus) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth) : Prop :=
  ∀ f, BddSymbol f → ∀ v, (D f v : T.H) = B.read f (v : T.H)

def Kernels (T : Theory) (D : (E4 → ℂ) → Module.End ℂ T.U.smooth)
    (l : List (T.L × Test × (E4 → ℂ))) : Module.End ℂ T.U.smooth :=
  (l.map fun p => T.field p.1 p.2.1 * D p.2.2).prod

def SymbolClaim : Prop :=
  ∀ {T : Theory}, Seed T → ChargeLift.Data T →
    Nonempty T.U.BorelCalculus ∧ ∀ B : T.U.BorelCalculus,
    ∃ D, Realizes B D ∧ ∀ f, BddSymbol f → ∀ v, Closed T v → Closed T (D f v)

def SpectralClaim : Prop :=
  ∀ {T : Theory}, Seed T → Graded T → ChargeLift.Data T → T.a ≠ 0 →
    EnergyBound T → Spin T → ∀ E : T.H → T.U.smooth, Projection T E →
    ∀ z, Values T E z → ∀ B : T.U.BorelCalculus, ∀ D, Realizes B D →
    ∀ l : List (T.L × Test × (E4 → ℂ)), (∀ p ∈ l, Chiral T p.1 ∧ BddSymbol p.2.2) →
    ∀ v : T.H, (E (Kernels T D l (E v)) : T.H) =
      (l.map fun p => (∫ x, p.2.1 x) * p.2.2 0).prod • (l.map fun p => z p.1).prod (E v)

def heat (t : ℝ) (p : E4) : ℂ := (Real.exp (-t * max (p 0) 0) : ℂ)

def HeatClaim : Prop :=
  ∀ {T : Theory}, (B : T.U.BorelCalculus) →
    (∀ t, 0 ≤ t → ‖B.read (heat t)‖ ≤ 1 ∧
      ∀ v, ⟪v,B.read (heat t) v⟫_ℂ = ∫ p, (Real.exp (-t * p 0) : ℂ) ∂B.μ v) ∧
    B.read (heat 0) = 1 ∧ ∀ t u, 0 ≤ t → 0 ≤ u →
    B.read (heat (t + u)) = B.read (heat t) * B.read (heat u)

#print axioms ChiralValues.Realizes
#print axioms ChiralValues.Kernels
#print axioms ChiralValues.SymbolClaim
#print axioms ChiralValues.SpectralClaim
#print axioms ChiralValues.heat
#print axioms ChiralValues.HeatClaim
end ChiralValues
