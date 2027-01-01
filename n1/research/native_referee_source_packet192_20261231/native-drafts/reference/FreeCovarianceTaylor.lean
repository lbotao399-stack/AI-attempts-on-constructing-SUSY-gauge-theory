import FreeCovariancePDE

/-! Finite jet realization interface for the literal covariance packet
relation. The analytic construction uses the actual separated free PDE
and homogeneous Taylor polynomials followed by radialization. The
remaining finite typed theorem here is linear algebra, independent of
reflection positivity or the mass-shell/Fourier source.

For even legs the two choices of Smooth are the real and imaginary
parts of a radialized complex curvature column. For odd legs use
one Grassmann generator, and use the zero field for the second choice.
The linear functionals are scalar augmentation (with factor i for the
imaginary read) or extension of the coefficient of that one generator.
-/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeDag.RingSplit.FreeModel
open LinearJets.RadialRaw
namespace LinearJets.RadialGaussian

def legRaw (even : Bool) : LegCoeffs →ₗ[ℂ] Raw :=
  Finsupp.linearCombination ℂ fun p =>
    if isOdd p = !even then FreeAlgebra.ι ℂ p else 0

theorem symbol_legRaw (even : Bool) (p : LegCoeffs) :
    symbol (legRaw even p) =
      (if even then ev (packetMap even p) else od (packetMap even p)) := by
  classical
  induction p using Finsupp.induction_linear with
  | zero => cases even <;> simp [legRaw,packetMap]
  | add p q hp hq =>
    cases even <;> simp_all [map_add]
  | single a c =>
    rcases a with ⟨a,b⟩
    cases a <;> cases even <;>
      simp [legRaw,packetMap,Finsupp.linearCombination_single,
        isOdd,packet,symbol,FreeAlgebra.lift_ι_apply]

/-- The exact finite covariance column, read in two globally smooth
free radial fields. The two scalar functionals include all complex
coefficients; no parameter is chosen independently for a polynomial. -/
structure FiniteCovarianceRead (even : Bool) (q : Factor) (x : R4)
    (p : LegCoeffs) where
  Φ₁ : Smooth
  Φ₂ : Smooth
  free₁ : Φ₁.Free
  free₂ : Φ₂.Free
  read₁ : Smooth.Grassmann Φ₁.size →ₗ[ℂ] ℂ
  read₂ : Smooth.Grassmann Φ₂.size →ₗ[ℂ] ℂ
  match_read : ∀ a ∈ p.support, isOdd a = !even →
    read₁ (leading Φ₁ a)+read₂ (leading Φ₂ a)=pairKernel a q x

theorem finite_read_exact (even : Bool) (q : Factor) (x : R4)
    (p : LegCoeffs) (h : FiniteCovarianceRead even q x p) :
    h.read₁ (linValue h.Φ₁ (legRaw even p))+
      h.read₂ (linValue h.Φ₂ (legRaw even p)) = covRead even q x p := by
  classical
  unfold legRaw covRead Finsupp.linearCombination
  simp only [Finsupp.sum, map_sum,map_smul]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases e : isOdd a = !even
  · simp only [if_pos e,linValue,FreeAlgebra.lift_ι_apply,smul_eq_mul]
    rw [←mul_add,h.match_read a ha e]
  · simp [if_neg e]

/-- Supply this premise by the local Taylor construction. It depends
only on the finitely many leg derivative orders (not on their coefficient
relations). The same local derivative data solves the global polynomial
free equations exactly. -/
def LocalCovarianceJetRealization : Prop :=
  ∀ even q x, x≠0 → ∀ p, Nonempty (FiniteCovarianceRead even q x p)

theorem packetRelation_of_localJets (K : OrdinaryFreeKernel)
    (J : LocalCovarianceJetRealization) : CovariancePacketRelation := by
  intro even q x hx p hp
  obtain ⟨h⟩:= J even q x hx p
  have hs : symbol (legRaw even p)=0 := by
    change packetMap even p=0 at hp
    rw [symbol_legRaw,hp]
    cases even <;> simp
  change covRead even q x p=0
  rw [←finite_read_exact even q x p h,
    K _ hs h.Φ₁ h.free₁,K _ hs h.Φ₂ h.free₂,map_zero,map_zero,add_zero]

#print axioms LinearJets.RadialGaussian.packetRelation_of_localJets
end LinearJets.RadialGaussian
