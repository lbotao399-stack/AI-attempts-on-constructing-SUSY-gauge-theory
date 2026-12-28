import LocalBounds.WholeDomain
import LocalBounds.RigidCore

/-!
# Passing from an actual operator to its regular point form

The two truncations act simultaneously. A uniform two-sided estimate and
the adjoint on the common domain justify this passage without any norm
continuity assumption on either unbounded operator.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

def Compose.cutGrowth (s : Sector D) (A : Ops D) (M : ℝ) (n : ℕ) :=
  0 ≤ M ∧ ∀ e : ℝ, 0 < e → ‖cutAt s e A‖ ≤ M * (1+e)^n

theorem Compose.fixed_word (h : cutGrowth s A M n) :
    wholeBounds s (fun _ => A) M n :=
  ⟨h.1,fun e he => ⟨cauchySeq_const _,fun _ => h.2 e he⟩⟩

def Compose.actualPoint (h : cutGrowth s A M n) : Point s := wordPoint (fixed_word h) 0

theorem Compose.actual_regular (m : Motion s) (h : cutGrowth s A M n) (u v : D) :
    (actualPoint h).regular.form u v = ⟪u,A.act v⟫_ℂ := by
  let T := tableValue m (actualPoint h) 0
  refine tendsto_nhds_unique ((actualPoint h).partial_limit u v) ?_
  rw [← show ⟪energyWeight s (n+3) u,T (energyWeight s (n+3) v)⟫_ℂ = ⟪u,A.act v⟫_ℂ
        from word_on_domain m (fixed_word h) 0 u v]
  exact ((weight_limit (n+3) s u).inner (𝕜:=ℂ)
    ((T.continuous.tendsto _).comp (weight_limit (n+3) s v))).congr'
    (Eventually.of_forall fun k => word_on_domain m (fixed_word h) 0 _ _)

def Compose.pullOp (U : D ≃ₗᵢ[ℂ] D) (A : Ops D) : Ops D :=
  ⟨U.symm.toLinearEquiv.toLinearMap.comp (A.act.comp U.toLinearEquiv.toLinearMap),
    U.symm.toLinearEquiv.toLinearMap.comp (A.dagger.act.comp U.toLinearEquiv.toLinearMap),
    fun u v => by
      change ⟪U.symm (A.act (U u)),v⟫_ℂ = ⟪u,U.symm (A.dagger.act (U v))⟫_ℂ
      rw [← U.inner_map_map, U.apply_symm_apply,← U.inner_map_map u (U.symm _),U.apply_symm_apply,A.pair]⟩

omit [CompleteSpace H] in
theorem Compose.pull_form (U : D ≃ₗᵢ[ℂ] D) (A : Ops D) (u v : D) :
    ⟪u,(pullOp U A).act v⟫_ℂ = ⟪U u,A.act (U v)⟫_ℂ := by
  change ⟪u,U.symm (A.act (U v))⟫_ℂ = _
  rw [← U.inner_map_map u (U.symm _),U.apply_symm_apply]

def Compose.translateOp (m : Motion s) (x : Spacetime) (A : Ops D) : Ops D :=
  pullOp (coreIso (translation_bands m x)).symm A

theorem Compose.translate_form (m : Motion s) (x : Spacetime) (A : Ops D) (u v : D) :
    ⟪u,(translateOp m x A).act v⟫_ℂ = ⟪m.move x u,A.act (m.move x v)⟫_ℂ :=
  pull_form _ _ _ _

#print axioms XuGap.Compose.fixed_word
#print axioms XuGap.Compose.actual_regular
#print axioms XuGap.Compose.pull_form
#print axioms XuGap.Compose.translate_form
end XuGap
