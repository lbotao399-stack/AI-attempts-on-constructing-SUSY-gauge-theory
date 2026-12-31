import ChargeLimit.OneFieldSpace
import ChargeLimit.OneFieldOrder

/-! A signed derivative inequality using only two-field numbers on a single label. The test function varies in the countable dense alphabet. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Spectral LineDeriv
open Complex (I)

def vector (m : Word → ℂ) (d : Paper.Field) (f : Test) (μ : Fin 4) :=
  I * entry m [(d,f)] [(d,partialTest f μ)]

def amount (m : Word → ℂ) (d : Paper.Field) (f : Test) (s : Fin 2 → ℂ) : ℝ :=
  (∑ μ, spin s μ * vector m d f μ).re

def Inequalities (B : TestFamily) (m : Word → ℂ) : Prop :=
  ∀ (d : Paper.Field) (f : Test), f ∈ B.letters → ∀ s, 0 ≤ amount m d f s

lemma vector_cont (W : SectorBase T) (d : Paper.Field) (μ : Fin 4) :
    Continuous fun f => vector (vacuumNumber (kinBase W)) d f μ := by
  simp only [vector,← momentum_pair W,momentum_apply,inner_smul_right]
  have hd : Continuous (fun f => partialTest f μ) :=
    (lineDerivOpCLM ℝ Test (EuclideanSpace.single μ (1:ℝ)) : Test →L[ℝ] Test).continuous
  exact continuous_const.mul ((state W d).continuous.inner ((state W d).continuous.comp hd))

lemma amount_cont (W : SectorBase T) (d : Paper.Field) (s : Fin 2 → ℂ) :
    Continuous fun f => amount (vacuumNumber (kinBase W)) d f s :=
  Complex.continuous_re.comp (continuous_finsetSum _ fun μ _ =>
    continuous_const.mul (vector_cont W d μ))

theorem Inequalities.all (W : SectorBase T) (h : Inequalities B (vacuumNumber (kinBase W)))
    (d : Paper.Field) (f : Test) (s : Fin 2 → ℂ) :
    0 ≤ amount (vacuumNumber (kinBase W)) d f s :=
  closure_minimal (s:=B.letters) (t:={g | 0 ≤ amount (vacuumNumber (kinBase W)) d g s})
    (fun g hg => h d g hg s) (isClosed_le continuous_const (amount_cont W d s)) (B.dense_letters f)

lemma Match.vector {m' : Word → ℂ} (h : Match m m') (d : Paper.Field) (f : Test) (μ : Fin 4) :
    OneField.vector m d f μ = OneField.vector m' d f μ :=
  congrArg (I * ·) (h.entry _ _ rfl)

theorem Match.energy {m' : Word → ℂ} (h : Match m m') (B : TestFamily) :
    Inequalities B m ↔ Inequalities B m' := by
  unfold Inequalities amount
  simp only [h.vector]

end ChargeLimit.OneField
