import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An affiliated graph and its scaled orthogonal projection, Xu D.3

Symmetries on the two coordinates may differ, allowing graded locality
as well as affiliation. The first coordinate is the field input.
-/
noncomputable section
open scoped InnerProductSpace
namespace XuGap

abbrev GraphSpace (H : Type*) := WithLp 2 (H × H)

variable {H : Type*} [NormedAddCommGroup H]

def graphPair (x y : H) : GraphSpace H := (WithLp.equiv 2 (H × H)).symm (x,y)

theorem graphPair_norm (x y : H) : ‖graphPair x y‖^2 = ‖x‖^2 + ‖y‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

theorem graphPair_right (y : H) : ‖graphPair 0 y‖ = ‖y‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖(0 : H)‖^2 + ‖y‖^2) = _
  simp

theorem graphPair_left (x : H) : ‖graphPair x 0‖ = ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖x‖^2 + ‖(0 : H)‖^2) = _
  simp

variable [InnerProductSpace ℂ H]

structure FieldGraph (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  space : Submodule ℂ (GraphSpace H)
  closed : IsClosed (space : Set (GraphSpace H))
  single : ∀ y, graphPair 0 y ∈ space → y = 0

variable (S : FieldGraph H)

def FieldGraph.Rel (x y : H) : Prop := graphPair x y ∈ S.space

def FieldGraph.Dual (y z : H) : Prop :=
  ∀ x w, S.Rel x w → ⟪w, y⟫_ℂ = ⟪x, z⟫_ℂ

def FieldGraph.Stable (U V : H →L[ℂ] H) : Prop :=
  ∀ x y, S.Rel x y → S.Rel (U x) (V y)

/-- The graph of the field divided by t when t is positive. -/
def FieldGraph.scaledGraph (t : ℝ) : Submodule ℂ (GraphSpace H) where
  carrier := {v | S.Rel v.fst ((t : ℂ) • v.snd)}
  zero_mem' := by
    change graphPair 0 ((t : ℂ) • (0 : H)) ∈ S.space
    rw [smul_zero]
    exact S.space.zero_mem
  add_mem' := by
    intro a b ha hb
    change S.Rel (a.fst + b.fst) ((t : ℂ) • (a.snd + b.snd))
    rw [smul_add]
    exact S.space.add_mem ha hb
  smul_mem' := by
    intro c a ha
    change S.Rel (c • a.fst) ((t : ℂ) • c • a.snd)
    rw [smul_comm]
    exact S.space.smul_mem c ha

theorem FieldGraph.closed_scaled (t : ℝ) :
    IsClosed (S.scaledGraph t : Set (GraphSpace H)) := by
  have he := WithLp.prod_continuous_equiv 2 H H
  have hc : Continuous (fun v : GraphSpace H => graphPair v.fst ((t : ℂ) • v.snd)) :=
    (WithLp.prod_continuous_equiv_symm 2 H H).comp
      (he.fst.prodMk (continuous_const.smul he.snd))
  exact S.closed.preimage hc

variable [CompleteSpace H]

instance FieldGraph.scaledComplete (t : ℝ) : CompleteSpace (S.scaledGraph t) :=
  (S.closed_scaled t).completeSpace_coe

def FieldGraph.proj (t : ℝ) : GraphSpace H →L[ℂ] GraphSpace H :=
  (S.scaledGraph t).subtypeL.comp (S.scaledGraph t).orthogonalProjection

theorem FieldGraph.proj_mem (t : ℝ) (u : GraphSpace H) :
    S.proj t u ∈ S.scaledGraph t :=
  ((S.scaledGraph t).orthogonalProjection u).property

theorem FieldGraph.proj_orth (t : ℝ) (u v : GraphSpace H) (hv : v ∈ S.scaledGraph t) :
    ⟪u - S.proj t u, v⟫_ℂ = 0 :=
  Submodule.orthogonalProjection_inner_eq_zero u v hv

theorem FieldGraph.proj_norm (t : ℝ) (u : GraphSpace H) : ‖S.proj t u‖ ≤ ‖u‖ := by
  have h := (S.scaledGraph t).orthogonalProjection.le_of_opNorm_le
    (Submodule.orthogonalProjection_norm_le (S.scaledGraph t)) u
  rw [one_mul] at h
  exact h

theorem FieldGraph.proj_fix (t : ℝ) (u : GraphSpace H) (hu : u ∈ S.scaledGraph t) :
    S.proj t u = u :=
  Submodule.orthogonalProjection_eq_self_iff.mpr hu

theorem FieldGraph.proj_symm (t : ℝ) (u v : GraphSpace H) :
    ⟪S.proj t u, v⟫_ℂ = ⟪u, S.proj t v⟫_ℂ := by
  have a := S.proj_orth t u _ (S.proj_mem t v)
  have b := inner_eq_zero_symm.mp (S.proj_orth t v _ (S.proj_mem t u))
  rw [inner_sub_left, sub_eq_zero] at a
  rw [inner_sub_right, sub_eq_zero] at b
  exact b.trans a.symm

theorem FieldGraph.proj_energy (t : ℝ) (u : GraphSpace H) :
    (⟪u, S.proj t u⟫_ℂ).re = ‖S.proj t u‖^2 := by
  have a := S.proj_orth t u _ (S.proj_mem t u)
  rw [inner_sub_left, sub_eq_zero] at a
  rw [a]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (S.proj t u)

def graphAction (U V : H →L[ℂ] H) (u : GraphSpace H) : GraphSpace H :=
  graphPair (U u.fst) (V u.snd)

omit [CompleteSpace H] in
theorem FieldGraph.scaled_stable (t : ℝ) {U V : H →L[ℂ] H}
    (h : S.Stable U V) (u : GraphSpace H) (hu : u ∈ S.scaledGraph t) :
    graphAction U V u ∈ S.scaledGraph t := by
  have ha := h u.fst ((t : ℂ) • u.snd) hu
  rw [map_smul] at ha
  exact ha

theorem FieldGraph.intertwine (t : ℝ) {U V : H →L[ℂ] H}
    (h : S.Stable U V) (k : S.Stable (ContinuousLinearMap.adjoint U)
      (ContinuousLinearMap.adjoint V)) (u : GraphSpace H) :
    S.proj t (graphAction U V u) = graphAction U V (S.proj t u) := by
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero
    (S.scaled_stable t h _ (S.proj_mem t u)) ?_
  intro w hw
  have a := S.proj_orth t u _ (S.scaled_stable t k w hw)
  rw [inner_sub_left, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at a ⊢
  simpa only [graphAction, graphPair, WithLp.equiv_symm_fst, WithLp.equiv_symm_snd,
    ContinuousLinearMap.adjoint_inner_right] using a

#print axioms XuGap.graphPair_norm
#print axioms XuGap.graphPair_right
#print axioms XuGap.graphPair_left
#print axioms XuGap.FieldGraph.closed_scaled
#print axioms XuGap.FieldGraph.proj_mem
#print axioms XuGap.FieldGraph.proj_orth
#print axioms XuGap.FieldGraph.proj_norm
#print axioms XuGap.FieldGraph.proj_fix
#print axioms XuGap.FieldGraph.proj_symm
#print axioms XuGap.FieldGraph.proj_energy
#print axioms XuGap.FieldGraph.scaled_stable
#print axioms XuGap.FieldGraph.intertwine

end XuGap
