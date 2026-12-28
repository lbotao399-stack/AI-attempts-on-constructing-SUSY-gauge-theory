import LocalBounds.MeanProbe
/-! Recover covariance of each normalized mean coefficient
from comparisons of scalar measurements. The same transformation
rule can later be applied just to generators of the spin action. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {z : Z} {poly : tensorOrbits A} {hz : direction z 0 = 1}

attribute [local instance] mean_finite

variable {Y : I → ℝ → firstForm ℂ} {W : AngularWord P meanSlot}

def Compose.meanComparison (P : Separated I V) (Y : I → ℝ → firstForm ℂ)
    (C : Module.End ℂ V) (L R : Z → Z) : Prop :=
  ∀ j, ∃ j', (∀ b, P.eval j (C b) = P.eval j' b) ∧
    ∀ x y z, Tendsto (fun t => Y j' t x y z - Y j t (L x) (R y) (R z)) atTop (𝓝 0)

def Compose.measuredFirst (P : Separated I V) (Y : I → ℝ → firstForm ℂ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ r, meanComparison P Y (A r).toLinearMap (spinorProduct (r:Mat2)) (dottedImage r)

def Compose.fittedMeanColumn (e : W.test = fun b j t => meanInput Y j t b)
    (k : Fin W.n) : firstForm V :=
  tripleFields ((LinearMap.proj k).comp
    (reducedTable W (by rw [e]; exact mean_linear Y)))

theorem Compose.fitted_mean_column_value (e : W.test = fun b j t => meanInput Y j t b)
    (k : Fin W.n) (x y z : Z) :
    fittedMeanColumn e k x y z = reduceFields W.c (W.field (meanProbe x y z)) k := rfl

theorem Compose.measured_mean_action (e : W.test = fun b j t => meanInput Y j t b)
    {C : Module.End ℂ V} {L R : Z → Z} (cov : meanComparison P Y C L R)
    (k : Fin W.n) (x y z : Z) :
    C (fittedMeanColumn e k x y z) = fittedMeanColumn e k (L x) (R y) (R z) := by
  apply P.detects
  intro j
  obtain ⟨j',r,s⟩ := cov j
  have h := weak_word W (meanProbe x y z) j'
  have h' := weak_word W (meanProbe (L x) (R y) (R z)) j
  rw [e] at h h'
  have u := weak_detect h h' (s x y z)
  rw [r,fitted_mean_column_value,fitted_mean_column_value,reduce_evaluation,reduce_evaluation,u]

theorem Compose.measured_mean_tail (e : W.test = fun b j t => meanInput Y j t b) :
    meanRemainder P W.c (fittedMeanColumn e) (meanSample Y) := by
  intro u i j
  have h := (reducedWord W).rem (meanProbe (leftUnit i) u u) j
  change Tendsto (fun t => W.test (meanProbe (leftUnit i) u u) j t -
    ∑ k, W.c k t • P.eval j (fittedMeanColumn e k (leftUnit i) u u)) atTop (𝓝 0) at h
  rw [e] at h
  exact h

theorem Compose.measured_mean (fit : basisFit P (meanInput Y)) (law : measuredFirst P Y A) :
    ∃ (n : ℕ) (d : Fin n → ℝ → ℂ) (X : Fin n → firstForm V),
      meanRemainder P d X (meanSample Y) ∧ ∀ k, firstTensor A (X k) := by
  obtain ⟨W,e⟩ := mean_table fit
  exact ⟨W.n,W.c,fittedMeanColumn e,measured_mean_tail e,fun k r => measured_mean_action e (law r) k⟩

#print axioms XuGap.Compose.fitted_mean_column_value
#print axioms XuGap.Compose.measured_mean_action
#print axioms XuGap.Compose.measured_mean_tail
#print axioms XuGap.Compose.measured_mean
end XuGap
