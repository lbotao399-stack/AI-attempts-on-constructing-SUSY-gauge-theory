import XuGap.FilledOnset
import XuGap.FilledTerminal
import XuGap.FilledVolume

/-!
# Parameters which can be chosen before the period

All intensive constants in one place. The output radius and the
price per cell will have no argument for the total number of cells,
the cutoff or the number of labels actually used.
-/

noncomputable section
open Real
namespace XuGap.Filled

structure Data where
  t : ℕ
  G : ℝ
  C : ℝ
  v : ℝ
  M : ℝ
  u : ℝ
  k : ℕ
  hG : 0 ≤ G
  hC : 0 ≤ C
  hv : 0 ≤ v

structure Plan (S : Scale) (B : Data) where
  O : Onset S
  ρ : ℝ
  pos : 0 < ρ
  unit : ρ ≤ 1
  small : ∀ j, S.P j * (2 * (B.G*B.C*shell * ρ * O.cap (j+1))) ≤ 1/2

variable {S : Scale} {B : Data}

theorem Onset.plan (O : Onset S) (B : Data) : ∃ P : Plan S B, P.O = O := by
  obtain ⟨ρ,hρ,h₁,hs⟩ := O.choose (mul_nonneg (mul_nonneg B.hG B.hC) shell_pos.le)
  exact ⟨⟨O,ρ,hρ,h₁,hs⟩,rfl⟩

theorem Scale.plan (S : Scale) (B : Data) : Nonempty (Plan S B) := by
  obtain ⟨O⟩ := S.threshold
  exact ⟨(O.plan B).choose⟩

variable (P : Plan S B)

def Plan.r : ℝ := P.O.radius P.ρ 0

def Plan.b : ℝ := B.G*B.C*shell * P.ρ

def Plan.cost : ℝ := B.M +
  P.O.liftCost B.t * (B.v * exp (4*S.d B.t) * (P.b * exp (-S.a B.t))) +
  B.v * P.b * P.O.density

def Plan.base : ℝ := exp (B.u + P.cost) / P.r ^ B.k

theorem Plan.r_pos : 0 < P.r := P.O.radius_pos P.pos _

theorem Plan.r_unit : P.r ≤ 1 :=
  (P.O.radius_le P.pos.le 0).trans <| mul_le_one₀ P.unit (exp_pos _).le
    (exp_le_one_iff.mpr <| neg_nonpos.mpr (S.Hpos 0))

theorem Plan.b_nn : 0 ≤ P.b :=
  mul_nonneg (mul_nonneg (mul_nonneg B.hG B.hC) shell_pos.le) P.pos.le

theorem Plan.base_pos : 0 < P.base := div_pos (exp_pos _) (pow_pos P.r_pos _)

#print axioms XuGap.Filled.Data
#print axioms XuGap.Filled.Plan
#print axioms XuGap.Filled.Onset.plan
#print axioms XuGap.Filled.Scale.plan
#print axioms XuGap.Filled.Plan.r
#print axioms XuGap.Filled.Plan.b
#print axioms XuGap.Filled.Plan.cost
#print axioms XuGap.Filled.Plan.base
#print axioms XuGap.Filled.Plan.r_pos
#print axioms XuGap.Filled.Plan.r_unit
#print axioms XuGap.Filled.Plan.b_nn
#print axioms XuGap.Filled.Plan.base_pos

end XuGap.Filled
