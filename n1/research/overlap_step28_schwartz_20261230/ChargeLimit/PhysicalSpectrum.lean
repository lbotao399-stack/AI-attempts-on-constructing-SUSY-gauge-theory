import ChargeLimit.MixedSupport
import ChargeLimit.PhysicalClosure

/-! The exact spectrum clause in the time-last frame of the
article, on the original Hilbert space. -/
noncomputable section
open Paper Filter MeasureTheory Matrix Complex
open scoped InnerProductSpace
namespace ChargeLimit.Physical
open Spectral
variable {T : QuantumTheory}

def SpectrumCondition (T : QuantumTheory) : Prop :=
  ∀ f : Test, (∀ p : Fin 4 → ℝ, 0 ≤ p 3 → 0 ≤ lorentzForm p p →
    ∫ x : X, exp (I * lorentzForm p x) * f x = 0) →
      ∀ v, (∫ x : X, f x • T.poincare x 1 v) = 0

def translations (W : SectorBase T) : Rep T.H where
  U x := T.poincare x 1
  zero v := by simp [W.poincare_one]
  add x y v := by
    have he := W.poincare_mul x y 1 1
    rw [lorentz_one,one_mulVec,one_mul] at he
    exact congrArg (fun a : T.H ≃ₗᵢ[ℂ] T.H => a v) he
  cont v := (W.poincare_continuous v).comp
    (continuous_id.prodMk (continuous_const (y:=(1:Spin))))

def translationCore (W : SectorBase T) : (translations W).Core T.domain where
  dense := domain_dense W
  stable x v := W.poincare_domain x 1 _ v.property
  P μ := (translationFlow W μ).generator
  diff μ v := by
    change HasDerivAt (fun t => (translationFlow W μ).U t v)
      (I • (-I • (translationFlow W μ).velocity v)) 0
    rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]
    exact ((translationFlow W μ).diff v).hasDerivAt

theorem spectrum_of_susy (W : SectorBase T) (a : Supersymmetry T) : SpectrumCondition T := by
  have hb : (translationCore W).Bracket :=
    fun v => ⟨fun i => a.Qstar i v,fun i => a.Q i v,fun i j => a.algebra i j v v⟩
  exact (translationCore W).spectral hb

/-- The diagonal mixed bracket is deduced from limiting local
identities *before* the spectrum condition is available. No same-hand
bracket or transformation law is needed. -/
theorem spectrum_of_pair (W : SectorBase T) (D : WordCore W)
    {z y : ℂ} {c : conserved T z y} {Q S : Charge T}
    (p : LimitPair (kinBase W) c Q S)
    (h : ∀ i j, ClosureLaw (direct c i) (opposite (kinBase W) c j) (mixedWeight i j)) :
    SpectrumCondition T := by
  have hb : (translationCore W).Bracket := by
    intro v
    refine ⟨fun i => S i v,fun i => Q i v,fun i j => ?_⟩
    exact ((p.plus i).algebra (p.minus j) W D (h i j) v v).trans
      (momentumForm_mixed W i j v v)
  exact (translationCore W).spectral hb

end ChargeLimit.Physical
