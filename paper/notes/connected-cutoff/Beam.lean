import YM.CF.Spire.City
import YM.CF.Tap.Gamin

/-! # Preservation of a marked vacuum contraction in one fermion step

The vector is arbitrary. In particular there is no restriction to the
line spanned by a vacuum ket and no inversion of its vacuum contraction. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice NormedSpace
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra

section
variable {n : Type*} [LinearOrder n] [Fintype n]

theorem fixed_line {P W V : Op n} (hp : IsStarProjection P)
    (hc : Commute W P) (hi : V * W = 1) {q : Wave n} (hq : Sea P q) (v : Wave n) :
    skyGlow q W q ≠ 0 ∧
    inner ℂ q ((skyGlow q W q)⁻¹ • acts (quant W) v) = inner ℂ q v := by
  have hs : acts (quant W) q = skyGlow q W q • q := by
    rw [skyGlow,← Sea.scalar hp hq,← act_mul,mull hc,act_mul,hq.1]
  have hn : skyGlow q W q ≠ 0 := by
    intro h
    rw [h,zero_smul] at hs
    have e : q = 0 := by
      calc
        q = acts (quant (V * W)) q := by rw [hi,quant_one,act_one]
        _ = 0 := by rw [quant_mul,act_mul,hs,map_zero]
    exact one_ne_zero (hq.2.symm.trans (by rw [e,norm_zero]))
  exact ⟨hn,by rw [inner_smul_right,presLine hp hc hq v hs,inv_mul_cancel_left₀ hn]⟩

end
variable {N a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}

/-- The normalization in the scale map uses only the reference line. -/
theorem scale_beam (Q : Op Slot) (v : Wave (Single N)) :
    let W := exp (-(Tap.plankP N Q))
    skyGlow (mateK N) W (mateK N) ≠ 0 ∧
    inner ℂ (mateK N) ((skyGlow (mateK N) W (mateK N))⁻¹ • acts (quant W) v) =
      inner ℂ (mateK N) v := by
  letI : NormedAlgebra ℚ (Op (Single N)) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Op (Single N))
  have hp : IsStarProjection (tickA N) := carts_p _ (cutM_idp _)
  exact fixed_line hp ((Tap.plank_tick Q).neg_right.exp_right.symm)
    (wind_inv (Tap.plankP N Q)) (tickB N) v

variable (P : Grasp Y B δ) (G : Ratio (CSide a B) (CSide b B))

theorem fire_beam (h : G.count = L) (k : P.roundZ ≤ (CSide a B).val)
    (x : nomA a b B) (g : JointB G x δ) (hd : 0 < δ)
    (M : Tulip.Male) (v : Wave (Single (CSide b B))) :
    inner ℂ (mateK (CSide a B))
      (fire (Vault.Thread j) G M (unionP x) (cartsL (switchG G).symm v)) =
      inner ℂ (mateK (CSide b B)) v := by
  rw [(Spire.shuttle G h k x g hd M).2]
  exact sigh _ _ (shelfG (switchG G).symm) _ _

/-- Apply the normalized scale change after the actual fermion transfer. -/
theorem step_beam (h : G.count = L) (k : P.roundZ ≤ (CSide a B).val)
    (x : nomA a b B) (g : JointB G x δ) (hd : 0 < δ)
    (M : Tulip.Male) (Q : Op Slot) (v : Wave (Single (CSide b B))) :
    let W := exp (-(Tap.plankP (CSide a B) Q))
    let q := mateK (CSide a B)
    let y := fire (Vault.Thread j) G M (unionP x) (cartsL (switchG G).symm v)
    inner ℂ q ((skyGlow q W q)⁻¹ • acts (quant W) y) =
      inner ℂ (mateK (CSide b B)) v := by
  intro W q y
  exact (scale_beam Q y).2.trans (fire_beam P G h k x g hd M v)

end
end Paper.Occupied
