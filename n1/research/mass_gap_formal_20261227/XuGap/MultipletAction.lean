import XuGap.MultipletLabels

/-!
# Passage of the graded variations to point readings between energy bands
-/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {R : H →ₗ[ℂ] D}
  {Q Q' : Module.End ℂ D} {B B' : H →L[ℂ] H}
  {A : ℕ → Module.End ℂ D} {X : H →L[ℂ] H}

def PointLimitOn (R : H →ₗ[ℂ] D) (A : ℕ → Module.End ℂ D) (X : H →L[ℂ] H) : Prop :=
  ∀ u v : H, Tendsto (fun n => ⟪R u,A n (R v)⟫_ℂ) atTop (𝓝 ⟪u,X v⟫_ℂ)

theorem PointLimitOn.unique {Y : H →L[ℂ] H} (h : PointLimitOn R A X) (k : PointLimitOn R A Y) :
    X = Y := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  exact fun u => tendsto_nhds_unique (h u v) (k u v)

theorem PointLimitOn.rotated (h : PointLimitOn R A X)
    (adj : ∀ u v, ⟪Q' u,v⟫_ℂ = ⟪u,Q v⟫_ℂ)
    (cut : ∀ u v, ⟪B' u,v⟫_ℂ = ⟪u,B v⟫_ℂ)
    (left : ∀ x, R (B' x) = Q' (R x))
    (right : ∀ x, R (B x) = Q (R x)) (p : Bool) :
    PointLimitOn R (fun n => rotatedAction Q p (A n)) (bandAct B p X) := by
  intro u v
  have l := h (B' u) v
  have r := h u (B v)
  simp only [left,adj,cut] at l
  simp only [right] at r
  change Tendsto (fun n => ⟪R u,rotatedAction Q p (A n) (R v)⟫_ℂ)
    atTop (𝓝 ⟪u,rotatedAction B p X v⟫_ℂ)
  cases p
  · simpa only [rotatedAction,LinearMap.smul_apply,gradedAction_even,LinearMap.sub_apply,
      Module.End.mul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,inner_smul_right,inner_sub_right] using
      (l.sub r).const_mul descentPhase
  · simpa only [rotatedAction,LinearMap.smul_apply,gradedAction_odd,LinearMap.add_apply,
      Module.End.mul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.mul_apply,inner_smul_right,inner_add_right] using
      (l.add r).const_mul descentPhase

variable [CompleteSpace H] {G : Superalgebra D} {P : ℝ → H →L[ℂ] H}
    {E : ℝ} {r : EnergyCut (G.P 0) P}

theorem PointLimitOn.undotted {he : 0 ≤ E} (h : PointLimitOn (r.core he) A X)
    (i : Fin 2) (p : Bool) :
    PointLimitOn (r.core he) (fun n => G.undotted i p (A n)) (bandAct (G.bandQ r i E) p X) := by
  rw [Superalgebra.bandQ,dif_pos he]
  apply h.rotated (Q' := G.bar i) (B' := G.cutBar r he i) (G.adj_bar i)
  · intro x y
    rw [← G.cut_adjoint r he i,ContinuousLinearMap.adjoint_inner_left]
  · exact fun x => Subtype.ext (G.preserve r he (r.core_fixed he x) i).2
  · exact fun x => Subtype.ext (G.preserve r he (r.core_fixed he x) i).1

theorem PointLimitOn.dotted {he : 0 ≤ E} (h : PointLimitOn (r.core he) A X)
    (i : Fin 2) (p : Bool) :
    PointLimitOn (r.core he) (fun n => G.dotted i p (A n)) (bandAct (G.bandBar r i E) p X) := by
  rw [Superalgebra.bandBar,dif_pos he]
  apply h.rotated (Q' := G.Q i) (B' := G.cutQ r he i) (G.adj i)
  · intro x y
    rw [← G.cut_adjoint r he i,ContinuousLinearMap.adjoint_inner_right]
  · exact fun x => Subtype.ext (G.preserve r he (r.core_fixed he x) i).1
  · exact fun x => Subtype.ext (G.preserve r he (r.core_fixed he x) i).2

#print axioms XuGap.PointLimitOn.unique
#print axioms XuGap.PointLimitOn.rotated
#print axioms XuGap.PointLimitOn.undotted
#print axioms XuGap.PointLimitOn.dotted

end XuGap
