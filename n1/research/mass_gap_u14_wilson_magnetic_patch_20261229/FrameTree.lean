import WilsonPatch.Orbit

/-!
# Integrating exactly the rooted tree under site rotations
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 475000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

def anchor (z : Site n) := incoming z (lead z)

def branches (n : ℕ) [NeZero n] := (univ : Finset (Site n)).erase 0

theorem spine (z : Site n) : endpoint (anchor z) = z := head_in _ _

theorem branch_size (n : ℕ) [NeZero n] : (branches n).card = n^4-1 := by
  have t : Fintype.card (Site n) = n^4 := by simp [Site];ring
  rw [branches,card_erase_of_mem (mem_univ _),card_univ,t]

theorem parent_lower (z : Site n) (p : z ∈ branches n) :
    address (anchor z).1 < address z :=
  Nat.lt_of_succ_le (address_step z _ (lead_nz (mem_erase.mp p).1)).le

theorem anchor_inj : Function.Injective (anchor (n:=n)) := by
  intro x y a
  have b := congrArg endpoint a
  rwa [spine,spine] at b

theorem tip_read {φ : SU2 → ℝ} (h : Continuous φ) (θ V A : Config n)
    (g : Sites n) {z : Site n} (p : z ∈ branches n) :
    (∫ u, linkTest φ θ V (oneEdge z u*g) A (anchor z) ∂gaugeHaar) =
      ∫ u, φ u ∂gaugeHaar := by
  let r := anchor z
  have e : r.1 ≠ z := fun k => (parent_lower z p).ne (congrArg address k)
  let l := (V r)⁻¹ * g r.1 * A r * θ r * (g z)⁻¹
  rw [←reverse_mean h l (θ r)⁻¹]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change φ ((V r)⁻¹ * changeFrame θ (oneEdge z u*g) A r) = φ (l*u⁻¹*(θ r)⁻¹)
  rw [changeFrame,untouched e,show endpoint r = z from spine z,inserted]
  simp only [l,mul_inv_rev,mul_assoc]

theorem side_read (φ : SU2 → ℝ) (θ V A : Config n)
    {z y : Site n} (p : y ∈ branches n) (e : y ≠ z)
    (h : address y ≤ address z) (u : SU2) (g : Sites n) :
    linkTest φ θ V (oneEdge z u*g) A (anchor y) = linkTest φ θ V g A (anchor y) := by
  have a : (anchor y).1 ≠ z :=
    fun t => ((parent_lower y p).trans_le h).ne (congrArg address t)
  simp only [linkTest,changeFrame,spine,untouched e,untouched a]

theorem fixed_site_cont {φ : SU2 → ℝ} (h : Continuous φ) (θ V A : Config n) (p : Link n) :
    Continuous (fun g => linkTest φ θ V g A p) := by
  have d (u : SU2) : Continuous (fun _ : Sites n => u) := continuous_const
  have b (z : Site n) : Continuous (fun g : Sites n => g z) := continuous_apply z
  refine Continuous.comp h (f:=fun g => (V p)⁻¹ * changeFrame θ g A p) ?_
  exact (d (V p)⁻¹).mul (((((b p.1).mul (d (A p))).mul (d (θ p))).mul
    (b (endpoint p)).inv).mul (d (θ p)⁻¹))

theorem tree_mean {φ : SU2 → ℝ} (h : Continuous φ) (θ V A : Config n) :
    (∫ g : Sites n, (∏ z ∈ branches n, linkTest φ θ V g A (anchor z)) ∂haarGrid (Site n)) =
      (∫ u, φ u ∂gaugeHaar) ^ (n^4-1) := by
  let f (z : Site n) (g : Sites n) := linkTest φ θ V g A (anchor z)
  have c (z) : Continuous (f z) :=
    fixed_site_cont h θ V A (anchor z)
  have t := triangular_mean address (branches n) f (fun _ => ∫ u, φ u ∂gaugeHaar) c
    (fun _ p g => tip_read h θ V A g p)
    (fun _ _ _ p e b => side_read φ θ V A p e b)
    (branches n) (Subset.refl _)
  rw [prod_const,branch_size] at t
  exact t

#print axioms XuGap.MagneticGrid.WilsonPatch.anchor
#print axioms XuGap.MagneticGrid.WilsonPatch.branches
#print axioms XuGap.MagneticGrid.WilsonPatch.spine
#print axioms XuGap.MagneticGrid.WilsonPatch.branch_size
#print axioms XuGap.MagneticGrid.WilsonPatch.parent_lower
#print axioms XuGap.MagneticGrid.WilsonPatch.anchor_inj
#print axioms XuGap.MagneticGrid.WilsonPatch.tip_read
#print axioms XuGap.MagneticGrid.WilsonPatch.side_read
#print axioms XuGap.MagneticGrid.WilsonPatch.fixed_site_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.tree_mean

end XuGap.MagneticGrid.WilsonPatch
