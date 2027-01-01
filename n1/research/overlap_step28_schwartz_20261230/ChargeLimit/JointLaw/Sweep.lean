import ChargeLimit.JointLaw.Actual

/-! Successive unweighted Haar averages eliminate one face and preserve the joint integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

lemma average_pos (p : Face) (hw : Continuous W) (hp : ∀ X, 0 < W X) (X : Fan) :
    0 < average p W X := by
  have hf : Continuous (fun g => W (Function.update X p g)) := hw.comp (update_cont p X)
  exact integral_pos_of_integrable_nonneg_nonzero hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => (hp _).le) (x:=1) (hp _).ne'

def mass (W : Fan → ℝ) := ∫ X, W X ∂Haar.law Face

lemma mass_average (p : Face) (hw : Continuous W) : mass (average p W) = mass W := by
  rw [mass,mass,Bulk.resample p hw]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  have he := Plaquettes.right (w:=fun g => W (Function.update X p g))
    (hw.comp (update_cont p X)) (X p)
  have hf (g : SU2) : Function.update X p (g * X p) = changeAt p g X := by
    funext q
    by_cases h : q = p
    · subst q
      rw [Function.update_self,hit]
    rw [Function.update_of_ne h,miss h]
  simp only [hf] at he
  exact he.symm

def Uses (S : Finset Face) (W : Fan → ℝ) : Prop :=
  ∀ X Y : Fan, (∀ p ∈ S, X p = Y p) → W X = W Y

lemma Uses.remove {S : Finset Face} (hw : Uses (insert p S) W) : Uses S (average p W) := by
  intro X Y h
  refine integral_congr_ae (Eventually.of_forall fun g => hw _ _ fun q hq => ?_)
  by_cases he : q = p
  · subst q
    rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne he,Function.update_of_ne he]
  exact h q ((Finset.mem_insert.mp hq).resolve_left he)

lemma Uses.empty (hw : Uses ∅ W) : W = fun _ => mass W := by
  funext X
  have he : W = fun _ => W X := funext fun Y => hw Y X (by simp)
  conv_rhs => rw [mass,he,integral_const,probReal_univ,one_smul]

end ChargeLimit.JointLaw
