import ChargeLimit.OneFieldSupport
import ChargeLimit.OneFieldInduction
import ChargeLimit.FieldDrift

/-! Each elementary field label gives its own invariant subspace of vacuum vectors. Test linearity permits the momentum inequalities to be checked one field at a time. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Spectral
open Complex (I)

def state (W : SectorBase T) (d : Paper.Field) : Test →L[ℂ] T.H :=
  insertionCLM W d (vacuum (kinBase W))

def sectorSpace (W : SectorBase T) (d : Paper.Field) : Submodule ℂ T.H :=
  LinearMap.range (state W d).toLinearMap

lemma included (W : SectorBase T) (d : Paper.Field) : sectorSpace W d ≤ T.domain := by
  rintro _ ⟨f,rfl⟩
  exact (T.field d f (vacuum (kinBase W))).property

lemma vacuum_move (W : SectorBase T) (d : Paper.Field) (x : X) (f : Test) :
    (translations W).U x (state W d f) = state W d (shiftBy x f) := by
  let V := kinBase W
  have he := shift_field V x d f (vacuum V)
  rw [fixed] at he
  exact congrArg T.domain.subtype he

lemma stable (W : SectorBase T) (d : Paper.Field) : Stable (translations W) (sectorSpace W d) := by
  rintro x _ ⟨f,rfl⟩
  exact ⟨shiftBy x f,(vacuum_move W d x f).symm⟩

lemma momentum_apply (W : SectorBase T) (d : Paper.Field) (f : Test) (μ : Fin 4) :
    T.momentum μ (state W d f) = I • state W d (partialTest f μ) := by
  have he := Realization.momentum_eval W μ (ket [(d,f)])
  rw [velocity_ket,basisVelocity,basisVelocity,map_zero,zero_sub,map_smul,map_neg,smul_neg,
    neg_smul,neg_neg,Realization.evaluation_ket,Realization.evaluation_ket] at he
  exact he

lemma momentum_pair (W : SectorBase T) (d : Paper.Field) (f : Test) (μ : Fin 4) :
    ⟪state W d f,T.momentum μ (state W d f)⟫_ℂ =
      I * entry (vacuumNumber (kinBase W)) [(d,f)] [(d,partialTest f μ)] := by
  rw [momentum_apply,inner_smul_right,
    ← gram_ket (entry (vacuumNumber (kinBase W))) [(d,f)] [(d,partialTest f μ)],
    ← Realization.pairing,
    Realization.evaluation_ket,Realization.evaluation_ket]
  rfl

end ChargeLimit.OneField
