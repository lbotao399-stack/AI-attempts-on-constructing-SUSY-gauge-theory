import LocalBounds.HighSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# From an algebraic span of physical point forms to the actual two columns

Finite support is extracted before any low-energy limit. Both columns
therefore use the same finite list of labels and coefficients.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient
local notation "OpH" => H →L[ℂ] H
variable {k h : ℕ} {X Y : ℝ → H →L[ℂ] H} {z z₀ : UniformGradient.Z}

def Compose.extremalLabel (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ) (a : Λ) :=
  F.parity a = true ∧ ∃ (n : Spatial) (d : ℕ), ‖n‖ = 1 ∧ 1 ≤ d ∧
    spinWeight T n ((d:ℝ)+1/2) (F.point a)

def Compose.highSpace (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ) :
    Submodule ℂ (D → D → ℂ) :=
  Submodule.span ℂ {A | ∃ a, extremalLabel T F a ∧ A = fun u v => (F.point a).form u v}

theorem Compose.high_space_finite {A : D → D → ℂ} (ha : A ∈ highSpace T F) :
    ∃ (k : ℕ) (l : Fin k → Λ) (c : Fin k → ℂ), (∀ i, extremalLabel T F (l i)) ∧
      ∀ u v : D, A u v = ∑ i, c i * (F.point (l i)).form u v := by
  classical
  obtain ⟨f,S,hs,_,eq⟩ := Submodule.mem_span_iff_exists_finset_subset.mp ha
  let b := (Fintype.equivFin S).symm
  choose l hl el using fun i => hs (show (b i).val ∈ (S : Set (D → D → ℂ)) from (b i).property)
  refine ⟨_,l,fun i => f (b i),hl,?_⟩
  intro u v
  have h : (∑ i, f (b i) • (b i).val) = A := by
    refine (b.sum_comp (fun a : S => f a • a.val)).trans ?_
    exact (Finset.sum_attach S (fun a => f a • a)).trans eq
  rw [← h]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [el i]

theorem Compose.high_space_read {A : D → D → ℂ} (ha : A ∈ highSpace T F)
    (eq : ∀ᶠ e in lo, ∀ he : 0 < e, ∀ u v : H, ⟪u,X e v⟫_ℂ =
      A (s.cut.core he.le u) (s.cut.core he.le v)) : highComponents T F X := by
  obtain ⟨k,l,c,hp,a⟩ := high_space_finite T ha
  refine ⟨k,l,c,hp,?_⟩
  filter_upwards [eq,self_mem_nhdsWithin] with e h he
  have he' : 0 < e := he
  ext v
  apply ext_inner_left ℂ
  intro u
  simp only [h he',a,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    inner_sum,inner_smul_right,Point.matrix _ he']

#print axioms XuGap.Compose.high_space_finite
#print axioms XuGap.Compose.high_space_read
end XuGap
