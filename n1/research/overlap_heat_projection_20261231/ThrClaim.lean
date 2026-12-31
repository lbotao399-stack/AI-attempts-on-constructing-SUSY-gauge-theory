import ThtClaim

/-!
# Comparison of four point functions at each fixed time with a single vacuum representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments

variable {T : Theory} {m : ℕ} {V ι : Type} [AddCommGroup V] [Module ℂ V]
variable {e : Basis ι ℂ V} {h : ℕ → Fin m → Test} {L : ℕ → V →ₗ[ℂ] T.L}
variable {A : ι → ι → ℂ} {r : ℕ → ℝ}

structure Reference (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  U : PoincareRep H
  Ω : H
  spectrum : U.SpectrumIn forwardCone
  unit : ‖Ω‖ = 1
  invariant : ∀ x, U.trans x Ω = Ω
  unique : ∀ w, (∀ x, U.trans x w = w) → w ∈ Submodule.span ℂ {Ω}

def level {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : Reference H) (K : ℝ → Test) (y : H) (k : ℕ) : ℝ :=
  ‖Band.smear R.U (K ((k : ℝ) + 1)) y‖ ^ 2

def plate (T : Theory) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L)
    (r : ℕ → ℝ) (κ : ℝ → Test) (i j : ι) (k q : ℕ) :=
  four T (h q) (L q (e i)) (L q (e j)) (atTime κ r k q)

def Comparison (test : (ℕ → ℝ) → ℝ → Prop)
    (T : Theory) (e : Basis ι ℂ V) (h : ℕ → Fin m → Test) (L : ℕ → V →ₗ[ℂ] T.L)
    (A : ι → ι → ℂ) (r : ℕ → ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (R : Reference H) (κ K : ℝ → Test), Recon.IsHeat κ ∧ Recon.IsHeat K ∧
    ∀ i j, ∃ y : H, ⟪R.Ω,y⟫_ℂ = A i j ∧
      ∀ k, test (plate T e h L r κ i j k) (level R K y k)

def Matches (f : ℕ → ℝ) (b : ℝ) : Prop := Tendsto f atTop (𝓝 b)

def Upper (f : ℕ → ℝ) (b : ℝ) : Prop := ∀ c > b, ∀ᶠ q in atTop, f q < c

def FixedTimes (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n, ∃ (p : Profiles n) (A : Width n → Width n → ℂ),
    Counts n A ∧ MeanLimit (P.limit s).T (labels n) p.h (readings (P.limit s) p) A ∧
    Comparison Upper (P.limit s).T (labels n) p.h (readings (P.limit s) p) A p.r

def FixedClaim : Prop :=
  ∀ {P : Programme}, (∀ s, EnergyZero (P.limit s).T → Fields (P.limit s).T) →
    FixedTimes P → SectorFreeLimit P

#print axioms HeatLimit.Reference
#print axioms HeatLimit.level
#print axioms HeatLimit.plate
#print axioms HeatLimit.Comparison
#print axioms HeatLimit.Matches
#print axioms HeatLimit.Upper
#print axioms HeatLimit.FixedTimes
#print axioms HeatLimit.FixedClaim
end HeatLimit
