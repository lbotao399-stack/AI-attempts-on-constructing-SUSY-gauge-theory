import SeparatedWindow
import SingleGrowth
import VaryingProducts
import LocalBounds.SmallProduct

/-!
# Uniform bounds for the complete separated word

The pair (distance, regularization index) varies inside products.
The ordinary Cauchy theorem is needed only at a fixed distance.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {a b : Λ} {M Δ : ℝ} {d : ℕ}
    (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

open Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)

theorem ordered_growth (loc : F.Local g pos t) (hw : w 0 = 0) (hu : ‖w‖ = 1)
    (a b : Λ) {α β : ℝ} (ha : α ∈ Icc (0:ℝ) 3) (hb : β ∈ Icc (0:ℝ) 3)
    (la : (F.point a).block =O[lo] (fun E : ℝ => E^α))
    (lb : (F.point b).block =O[lo] (fun E : ℝ => E^β)) :
    ∃ (n : ℕ) (C : ℝ), ∀ r : ℝ, ∀ hr : 1 ≤ r,
      wholeBounds (sector s (zero_lt_one.trans_le hr))
        (fun j => (↑(r^α*r^β) : ℂ) • orderedWord g pos F a b w r j) C n := by
  obtain ⟨X,hX⟩ := eventual_growth _ ha.1 la
  obtain ⟨Y,hY⟩ := eventual_growth _ hb.1 lb
  let K := Set.Ici (1:ℝ) × ℕ
  let l := fun i : Bool => if i then b else a
  let z := fun r : ℝ => fun i : Bool => if i then (↑(r^β) : ℂ) else (↑(r^α) : ℂ)
  let A := fun k : K => fun i : Bool => z k.1 i •
    siteRead g pos (F.point (l i)) k.2 (sitePosition w k.1 i)
  let positiveR := fun k : K => zero_lt_one.trans_le (show 1 ≤ k.1.val from k.1.property)
  let n := max (3+(F.point a).order) (3+(F.point b).order)
  have growth (k : K) (i : Bool) : cutGrowth (sector s (positiveR k)) (A k i) (max X Y) n := by
    cases i
    · exact enlarge_growth (site_growth g pos _ hX ha.2 k.1.property k.2
        (sitePosition w k.1 false)) (le_max_left _ _) (le_max_left _ _)
    · exact enlarge_growth (site_growth g pos _ hY hb.2 k.1.property k.2
        (sitePosition w k.1 true)) (le_max_right _ _) (le_max_right _ _)
  obtain ⟨N,C,hC⟩ := products (fun k => sector s (positiveR k)) (fun k => motion m (positiveR k))
    (fun k => generators g (positiveR k)) (fun k => positive (positiveR k) pos)
    (p := fun _ i => F.parity (l i)) (hX.constant.trans (le_max_left _ _)) growth
    (fun k => window g pos loc hw hu k.1.property l (z k.1) k.2)
  obtain ⟨_,_,o⟩ := ordered_bounds g pos loc hw hu a b
  refine ⟨N,C,fun r hr => whole_rescale _ (o r hr) _ ?_⟩
  intro j
  have h := hC (⟨r,hr⟩,j)
  simpa only [A,l,z,Bool.false_eq_true,if_false,if_true,orderedWord,
    smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul,mul_comm (↑(r^β) : ℂ) (↑(r^α) : ℂ)] using h

#print axioms XuGap.EnergyUnits.ordered_growth
end EnergyUnits
end XuGap
