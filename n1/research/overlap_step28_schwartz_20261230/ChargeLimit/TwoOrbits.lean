import ChargeLimit.DistantHull
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Average two matrix coefficients with the very same translates.
No mixing or pointwise cluster limit is required. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : Rep H)

abbrev Two (H : Type) := WithLp 2 (H × H)

def twice : Rep (Two H) where
  U x := LinearIsometryEquiv.withLpProdCongr 2 (R.U x) (R.U x)
  zero v := by
    change WithLp.toLp 2 (R.U 0 v.fst,R.U 0 v.snd) = _
    rw [R.zero,R.zero]
    rfl
  add a b v := by
    change WithLp.toLp 2 (R.U (a+b) v.fst,R.U (a+b) v.snd) = _
    rw [R.add,R.add]
    rfl
  cont v := (WithLp.prod_continuous_toLp 2 H H).comp ((R.cont v.fst).prodMk (R.cont v.snd))

variable [CompleteSpace H]

lemma twice_P (x y : H) :
    (R.twice.P (WithLp.toLp 2 (x,y)) : Two H) =
      WithLp.toLp 2 ((R.P x:H),(R.P y:H)) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro a
    change WithLp.toLp 2 (R.U a (R.P x),R.U a (R.P y)) = _
    rw [R.fixed_mem,R.fixed_mem]
  intro v hv
  have hf : v.fst ∈ R.fixedSpace := fun a => congrArg WithLp.fst (hv a)
  have hs : v.snd ∈ R.fixedSpace := fun a => congrArg WithLp.snd (hv a)
  change ⟪x-(R.P x:H),v.fst⟫_ℂ + ⟪y-(R.P y:H),v.snd⟫_ℂ = 0
  exact (congrArg₂ (·+·) (R.fixedSpace.starProjection_inner_eq_zero x _ hf)
    (R.fixedSpace.starProjection_inner_eq_zero y _ hs)).trans (zero_add _)

theorem two_coefficients (x y u v : H) (z : ℂ) {a : ℝ → X}
    (h : ∀ b, ∀ᶠ t in atTop, ⟪u,R.U (a t+b) x⟫_ℂ = z * ⟪R.U (a t+b) y,v⟫_ℂ) :
    ⟪u,(R.P x:H)⟫_ℂ = z * ⟪(R.P y:H),v⟫_ℂ := by
  let S : Set (Two H) := {w | ⟪u,w.fst⟫_ℂ = z * ⟪w.snd,v⟫_ℂ}
  have hS : IsClosed S := isClosed_eq
    (continuous_const.inner (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H H)))
    (continuous_const.mul ((continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H H)).inner continuous_const))
  have hc : Convex ℝ S := by
    intro p hp q hq c d _ _ _
    change ⟪u,c • p.fst+d • q.fst⟫_ℂ = z * ⟪c • p.snd+d • q.snd,v⟫_ℂ
    change ⟪u,p.fst⟫_ℂ = z * ⟪p.snd,v⟫_ℂ at hp
    change ⟪u,q.fst⟫_ℂ = z * ⟪q.snd,v⟫_ℂ at hq
    simp only [← Complex.coe_smul,inner_add_right,inner_add_left,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,hp,hq]
    ring
  have he := R.twice.P_closure (x:=WithLp.toLp 2 (x,y)) (a:=a) hc h
  rw [hS.closure_eq,R.twice_P] at he
  exact he

end ChargeLimit.Spectral.Rep
