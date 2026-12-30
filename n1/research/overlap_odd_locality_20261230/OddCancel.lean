import OddSmall
import OddPair

/-!
# The invariant anticommutator vanishes on every vector with small averages
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance GoT.Deriv Set

theorem cancel (s : Seed T) (d : Data T) (v : T.U.smooth) (m : Small T v)
    (V W : T.L) (pV : T.par V = -V) (pW : T.par W = -W) (f g : Test)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    {u : E4} (du : Direction u) (h : Faces u f g) :
    pair T V W f g v = 0 := by
  obtain ⟨i,A,a,l⟩ := bound_mix d V f 0
  obtain ⟨j,B,b,k⟩ := bound_mix d W g 0
  apply Subtype.ext
  change (pair T V W f g v : T.H) = 0
  apply norm_eq_zero.mp
  by_contra he
  let ε := ‖(pair T V W f g v : T.H)‖
  have ep : 0 < ε := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  obtain ⟨f',f₁,f₂⟩ := m V pV f cf u du {x | Cone u x} (fun x => wide du) j
    (ε / 2 / B) (by positivity)
  obtain ⟨g',g₁,g₂⟩ := m W pW g cg (-u) (flip_dir du) {y | Cone (-u) y}
    (fun y => wide (flip_dir du)) i (ε / 2 / A) (by positivity)
  have e := (l _ _ f₁ (T.field W g' v)).trans_lt ((lt_div_iff₀' a).mp g₂)
  have r := (k _ _ g₁ (T.field V f' v)).trans_lt ((lt_div_iff₀' b).mp f₂)
  rw [p0] at e r
  have z : ε < ε / 2 + ε / 2 := by
    change ‖(pair T V W f g v : T.H)‖ < _
    rw [← on_mix s d V W pV pW h f' g' f₁ g₁, pair, LinearMap.add_apply,
      Module.End.mul_apply, Module.End.mul_apply, Submodule.coe_add]
    exact (norm_add_le _ _).trans_lt (add_lt_add e r)
  linarith

#print axioms OddLocal.cancel
end OddLocal
