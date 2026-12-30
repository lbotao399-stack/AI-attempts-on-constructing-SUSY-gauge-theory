import GoT.Defs

/-!
# Integral formulas for the generators of arbitrary strongly continuous one-parameter subgroups
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open scoped ContDiff

structure Flow {G : Type} [Group G] [TopologicalSpace G] (k : ℝ → G) : Prop where
  continuous : Continuous k
  add (s t : ℝ) : k (s+t) = k s * k t

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

structure Line (V : ℝ → H ≃ₗᵢ[ℂ] H) : Prop where
  zero (v : H) : V 0 v = v
  add (s t : ℝ) (v : H) : V (s+t) v = V s (V t v)
  strong (v : H) : Continuous (fun s => V s v)

def average (V : ℝ → H ≃ₗᵢ[ℂ] H) (f : ℝ → ℂ) (v : H) : H :=
  ∫ s : ℝ, f s • V s v

def regularVectors (V : ℝ → H ≃ₗᵢ[ℂ] H) : Submodule ℂ H where
  carrier := {v | ContDiff ℝ ∞ (fun s => V s v)}
  zero_mem' := by simpa using contDiff_const
  add_mem' := by
    intro x y a b
    change ContDiff ℝ ∞ (fun s => V s x) at a
    change ContDiff ℝ ∞ (fun s => V s y) at b
    simpa using a.add b
  smul_mem' := by
    intro c v a
    change ContDiff ℝ ∞ (fun s => V s v) at a
    simpa using a.const_smul c

structure Generates (V : ℝ → H ≃ₗᵢ[ℂ] H) (J : Module.End ℂ (regularVectors V)) : Prop where
  dense : Dense ((regularVectors V) : Set H)
  symmetric (u v : regularVectors V) : ⟪(J u : H),(v : H)⟫_ℂ = ⟪(u : H),(J v : H)⟫_ℂ
  derivative (v : regularVectors V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => V t v) (Complex.I • V s (J v)) s
  integral (f : ℝ → ℂ) : ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ v : H, ∃ d : average V f v ∈ regularVectors V,
      (J ⟨average V f v,d⟩ : H) = Complex.I • average V (deriv f) v

def AverageClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H ≃ₗᵢ[ℂ] H}, Line V →
    ∀ {f : ℝ → ℂ}, ContDiff ℝ 1 f → HasCompactSupport f → ∀ v : H,
      Integrable (fun s => f s • V s v) ∧ ∀ s : ℝ,
      HasDerivAt (fun t => V t (average V f v)) (-(V s (average V (deriv f) v))) s

def GeneratorClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H ≃ₗᵢ[ℂ] H}, Line V → ∃ J, Generates V J

def FlowClaim : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] {k : ℝ → G}, Flow k →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (W : G →* (H ≃ₗᵢ[ℂ] H)), (∀ v, Continuous (fun g => W g v)) →
      Line (fun t => W (k t)) ∧ ∃ J, Generates (fun t => W (k t)) J

#print axioms OsReflection.Flow
#print axioms OsReflection.Line
#print axioms OsReflection.average
#print axioms OsReflection.regularVectors
#print axioms OsReflection.Generates
#print axioms OsReflection.AverageClaim
#print axioms OsReflection.GeneratorClaim
#print axioms OsReflection.FlowClaim
end OsReflection
