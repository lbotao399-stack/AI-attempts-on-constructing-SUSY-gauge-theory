import ChiralMean

/-!
# The root from one physical test of the local scalar relation

Use the vacuum among the separated readings. The implementing
variation is the minus dotted component of the same multiplet.
The angular reading is matched before taking its finite part.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose
open scoped InnerProduct
variable {g : Generators m} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}
    {l : Λ} {v : ℂ}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))

variable {a : Packet} {L : ℕ → Ops D} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

open UniformGradient
variable {Y I : Type} [AddCommGroup Y] [Module ℂ Y] {P₀ : Separated I Y}
    {S : DottedSpin Y Z} {fp : FinitePart} {ξ : ℂ}

def scalarReading {φ : Grading s} {q : Charges g φ} (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (a : Packet) (μ : Measure Ω)
    (P₀ : Separated I Y) (S : DottedSpin Y Z) (fp : FinitePart) (ξ : ℂ) : Prop :=
  ∃ (Φ : AngularWord P₀ Unit) (one y : Y) (i : I) (j : Y →ₗ[ℂ] V) (L : ℕ → Ops D),
    Φ.part fp () - ξ • one = S.q y ∧
    j (S.q y) = M.bar 1 (j y) ∧
    M.smear (encode (a.probe hookTests 0)) false (j one) = 1 ∧
    (∀ w, P₀.eval i w = ⟪s.Ω,M.smear (encode (a.probe hookTests 0)) false (j w) s.Ω⟫_ℂ) ∧
    (∀ n, (L n).act = (M.fz (encode (a.probe hookTests n))).scalar) ∧
    angularScalar m L μ (Φ.test () i)

theorem vacuum_exact (M : PointMultiplet q.physical V τ) (f : τ) (i : Fin 2) (y : V) :
    ⟪s.Ω,M.smear f false (M.bar i y) s.Ω⟫_ℂ = 0 := by
  have ha : q.physical.Q i s.Ω = 0 := (q.vacuum i).1
  have hb : q.physical.bar i s.Ω = 0 := (q.vacuum i).2
  rw [M.hbar,Bool.not_false,Superalgebra.dotted,rotatedAction,LinearMap.smul_apply,
    gradedAction_odd,LinearMap.smul_apply,inner_smul_right,LinearMap.add_apply,
    Module.End.mul_apply,Module.End.mul_apply,hb,map_zero,add_zero,← q.physical.adj,ha,
    inner_zero_left,mul_zero]

include unit mul strong motion in
theorem vacuum_square (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode (scalar_vacuum M encode a) f)
    (prob : IsProbabilityMeasure μ)
    (matchScalar : scalarReading M encode a μ P₀ S fp ξ) :
    scalar_vacuum M encode a ^ 2 = ξ := by
  obtain ⟨Φ,one,y,i,j,L,scalar,dotted,id,ev,leg,mean⟩ := matchScalar
  have unitValue : P₀.eval i one = 1 := by
    rw [ev,id,Module.End.one_apply,inner_self_eq_norm_sq_to_K,s.unit]
    simp
  have exactValue : P₀.eval i (S.q y) = 0 := by rw [ev,dotted,vacuum_exact]
  have read := congrArg (P₀.eval i) scalar
  rw [map_sub,map_smul,unitValue,smul_eq_mul,mul_one,exactValue,sub_eq_zero,
    ← AngularWord.test_part,scalar_mean T unit mul strong motion h leg prob mean fp] at read
  exact read

#print axioms XuGap.EnergyUnits.vacuum_exact
#print axioms XuGap.EnergyUnits.vacuum_square
end EnergyUnits
end XuGap
