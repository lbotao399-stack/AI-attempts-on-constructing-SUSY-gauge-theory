import XuGap.OriginalShortFrozenGenerator851
import XuGap.OriginalSeedEnergyAllocation944
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic

/-! Original (11.5) quantitative compulsory owner price on its literal
mandatory and frozen query lists. Energy rows share the same β and
true six-family affine-subtracted scalar values; the original geometric
seed-energy allocation is used before including the annular loss.
Other compulsory factors and frozen deficits cost one positive owner
price, not one independent rare event. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset XuGap
variable {X Seed Label L : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq X]
local instance (loc:Seed→X)(r:ℝ):DecidableEq (originalShortSeedComponent851 loc r):=Classical.decEq _

/-- Actual energy channels are the raw action and its selected affine
subtraction. The sign and physical channel weights are in E(l). -/
def originalSelectedEnergyKind851 : OriginalShortMandatoryKind851→Bool
  | .residualAction | .affineRow => true
  | _ => false

def originalCompulsoryOwnerEnergyRows851 (loc : Seed→X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalShortSeedComponent851 loc r) : Finset Label :=
  (originalShortMandatoryQueries851 loc r kind anchors owner).filter
    (fun l=> originalSelectedEnergyKind851 (kind l))

def originalCompulsoryOwnerRestRows851 (loc : Seed→X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalShortSeedComponent851 loc r) : Finset Label :=
  (originalShortMandatoryQueries851 loc r kind anchors owner).filter
    (fun l=> ¬originalSelectedEnergyKind851 (kind l))

/-- Literal factor for each generated physical label before integration. -/
def originalCompulsoryOwnerFactor851 (kind : Label→OriginalShortMandatoryKind851)
    (β : ℂ) (E : Label→ℝ) (rest : Label→ℂ) (l : Label) : ℂ :=
  if originalSelectedEnergyKind851 (kind l) then Complex.exp (-β*(E l:ℂ)) else rest l

/-- Exact complex norm of the energy product and the original remaining
mandatory/frozen functions, each actual label once. -/
theorem originalCompulsoryOwnerProductNorm851 (loc : Seed→X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalShortSeedComponent851 loc r) (β : ℂ)
    (E : Label→ℝ) (rest : Label→ℂ) (frozen : Finset L) (site : L→X) (frozenFactor : L→ℂ) :
    ‖(∏ l∈originalShortMandatoryQueries851 loc r kind anchors owner,
         originalCompulsoryOwnerFactor851 kind β E rest l)*
       (∏ l∈originalShortFrozenFor851 loc r frozen site owner,frozenFactor l)‖ =
      Real.exp (-β.re*(∑ l∈originalCompulsoryOwnerEnergyRows851 loc r kind anchors owner,E l)) *
      (‖∏ l∈originalCompulsoryOwnerRestRows851 loc r kind anchors owner,rest l‖ *
       ‖∏ l∈originalShortFrozenFor851 loc r frozen site owner,frozenFactor l‖) := by
  classical
  let A := originalCompulsoryOwnerEnergyRows851 loc r kind anchors owner
  let B := originalCompulsoryOwnerRestRows851 loc r kind anchors owner
  let S := originalShortMandatoryQueries851 loc r kind anchors owner
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l hl hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hl).2
  have hu : A∪B=S := by
    ext l
    simp only [A,B,S,originalCompulsoryOwnerEnergyRows851,originalCompulsoryOwnerRestRows851,
      Finset.mem_union,Finset.mem_filter]
    tauto
  have hA : ∏ l∈A, originalCompulsoryOwnerFactor851 kind β E rest l =
      ∏ l∈A, Complex.exp (-β*(E l:ℂ)) := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [originalCompulsoryOwnerFactor851,(Finset.mem_filter.mp hl).2]
  have hB : ∏ l∈B, originalCompulsoryOwnerFactor851 kind β E rest l =
      ∏ l∈B,rest l := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [originalCompulsoryOwnerFactor851,(Finset.mem_filter.mp hl).2]
  change ‖(∏ l∈S,originalCompulsoryOwnerFactor851 kind β E rest l)*
    (∏ l∈originalShortFrozenFor851 loc r frozen site owner,frozenFactor l)‖ = _
  rw [←hu,Finset.prod_union hd,hA,hB,←Complex.exp_sum,←Finset.mul_sum,norm_mul,norm_mul,Complex.norm_exp]
  rw [←Complex.ofReal_sum]
  simp [A,B,mul_assoc,Complex.mul_re]

/-- Actual numerical howner, with the original inner seed energy
allocation and one annular loss and one remaining owner log price.
All scalar input values belong to one literal owner product above. -/
theorem originalCompulsoryOwnerPrice851 (loc : Seed→X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalShortSeedComponent851 loc r) (β : ℂ) (hβ : 0≤β.re)
    (E : Label→ℝ) (rest : Label→ℂ) (frozen : Finset L) (site : L→X) (frozenFactor : L→ℂ)
    (m h p q J : ℕ) (hm : h≤m) (hq : q≤J*(p+h))
    (t T α b γ C δ c Ein annulus overhead : ℝ)
    (ht : 0<t) (hc : 0≤c) (ha : c≤α) (hg : c*(J:ℝ)≤γ)
    (hb : (c+C+c*(J:ℝ))*t≤b*T)
    (hInner : α*t^2*((m:ℝ)-(h:ℝ))+b*t*T*(h:ℝ)+γ*t^2*(p:ℝ)-
      C*t^2*(h:ℝ)-δ*t^2*((m:ℝ)+(q:ℝ)) ≤ Ein)
    (hEnergy : Ein-annulus ≤ ∑ l∈originalCompulsoryOwnerEnergyRows851 loc r kind anchors owner,E l)
    (hOverhead : ‖∏ l∈originalCompulsoryOwnerRestRows851 loc r kind anchors owner,rest l‖ *
      ‖∏ l∈originalShortFrozenFor851 loc r frozen site owner,frozenFactor l‖ ≤ Real.exp overhead) :
    ‖(∏ l∈originalShortMandatoryQueries851 loc r kind anchors owner,
         originalCompulsoryOwnerFactor851 kind β E rest l)*
       (∏ l∈originalShortFrozenFor851 loc r frozen site owner,frozenFactor l)‖ ≤
      Real.exp (-β.re*((c-δ)*t^2*((m:ℝ)+(q:ℝ))-annulus)+overhead) := by
  rw [originalCompulsoryOwnerProductNorm851]
  have hseed:=originalSeedEnergyAllocation944 m h p q J hm hq t T α b γ C δ c Ein ht hc ha hg hb hInner
  have hE : (c-δ)*t^2*((m:ℝ)+(q:ℝ))-annulus≤_ := (sub_le_sub_right hseed annulus).trans hEnergy
  rw [Real.exp_add]
  apply mul_le_mul (Real.exp_le_exp.mpr ?_) hOverhead (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
  exact mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr hβ)

#print axioms originalCompulsoryOwnerProductNorm851
#print axioms originalCompulsoryOwnerPrice851
end XuGap.NativeSchwartz
end
