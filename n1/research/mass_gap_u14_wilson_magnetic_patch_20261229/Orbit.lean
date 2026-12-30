import WilsonPatch.Triangle

/-!
# Translated product tests on links and site rotations
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 275000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

abbrev Sites (n : ℕ) := Board (Site n)

def changeFrame (θ : Config n) (g : Sites n) (A : Config n) : Config n :=
  fun p => g p.1 * A p * θ p * (g (endpoint p))⁻¹ * (θ p)⁻¹

def linkTest (φ : SU2 → ℝ) (θ V : Config n) (g : Sites n) (A : Config n) (p : Link n) :=
  φ ((V p)⁻¹ * changeFrame θ g A p)

def frameTest (φ : SU2 → ℝ) (θ V : Config n) (g : Sites n) (A : Config n) :=
  ∏ p, linkTest φ θ V g A p

theorem frame_cont (θ : Config n) (p : Link n) :
    Continuous (fun t : Sites n × Config n => changeFrame θ t.1 t.2 p) := by
  have a (i : Site n) : Continuous (fun t : Sites n × Config n => t.1 i) :=
    (continuous_apply i).comp continuous_fst
  have b : Continuous (fun t : Sites n × Config n => t.2 p) :=
    (continuous_apply p).comp continuous_snd
  have c (u : SU2) : Continuous (fun _ : Sites n × Config n => u) := continuous_const
  exact ((((a p.1).mul b).mul (c (θ p))).mul (a (endpoint p)).inv).mul (c (θ p)⁻¹)

theorem link_cont {φ : SU2 → ℝ} (h : Continuous φ) (θ V : Config n) (p : Link n) :
    Continuous (fun t : Sites n × Config n => linkTest φ θ V t.1 t.2 p) :=
  h.comp ((continuous_const (y:=(V p)⁻¹)).mul (frame_cont θ p))

theorem joint_cont {φ : SU2 → ℝ} (h : Continuous φ) (θ V : Config n) :
    Continuous (Function.uncurry (frameTest φ θ V)) :=
  continuous_finset_prod _ fun p _ => link_cont h θ V p

theorem link_average {φ : SU2 → ℝ} (h : Continuous φ) (θ V : Config n)
    (g : Sites n) (A : Config n) (p : Link n) :
    (∫ u, linkTest φ θ V g (oneEdge p u*A) p ∂gaugeHaar) = ∫ u, φ u ∂gaugeHaar := by
  let l := (V p)⁻¹ * g p.1
  let r := A p * θ p * (g (endpoint p))⁻¹ * (θ p)⁻¹
  rw [← direct_mean h l r]
  exact integral_congr_ae (Eventually.of_forall fun u => by
    simp only [linkTest,changeFrame,inserted,l,r,mul_assoc])

theorem fixed_link_cont {φ : SU2 → ℝ} (h : Continuous φ) (θ V : Config n)
    (g : Sites n) (p : Link n) :
    Continuous (fun A : Config n => linkTest φ θ V g A p) := by
  have d (u : SU2) : Continuous (fun _ : Config n => u) := continuous_const
  have b : Continuous (fun A : Config n => A p) := continuous_apply p
  refine Continuous.comp h (f:=fun A => (V p)⁻¹ * changeFrame θ g A p) ?_
  exact (d (V p)⁻¹).mul (((((d (g p.1)).mul b).mul (d (θ p))).mul
    (d (g (endpoint p))⁻¹)).mul (d (θ p)⁻¹))

theorem fixed_edge (φ : SU2 → ℝ) (θ V : Config n) (g : Sites n)
    {p r : Link n} (e : r ≠ p) (u : SU2) (A : Config n) :
    linkTest φ θ V g (oneEdge p u*A) r = linkTest φ θ V g A r := by
  rw [linkTest,linkTest,changeFrame,changeFrame,untouched e]

theorem frame_average {φ : SU2 → ℝ} (h : Continuous φ) (θ V : Config n) (g : Sites n) :
    (∫ A, frameTest φ θ V g A ∂linkMeasure n) = (∫ u, φ u ∂gaugeHaar) ^ (4*n^4) := by
  let f (p : Link n) (A : Config n) := linkTest φ θ V g A p
  have t := triangular_mean (I:=Link n) (fun _ => 0) univ f (fun _ => ∫ u, φ u ∂gaugeHaar)
    (fixed_link_cont h θ V g)
    (fun p _ A => link_average h θ V g A p)
    (fun _ _ _ _ e _ => fixed_edge φ θ V g e)
    univ (Subset.refl _)
  have e : Fintype.card (Link n) = 4*n^4 := by simp [Link,Site];ring
  rw [prod_const,card_univ,e] at t
  exact t

#print axioms XuGap.MagneticGrid.WilsonPatch.Sites
#print axioms XuGap.MagneticGrid.WilsonPatch.changeFrame
#print axioms XuGap.MagneticGrid.WilsonPatch.linkTest
#print axioms XuGap.MagneticGrid.WilsonPatch.frameTest
#print axioms XuGap.MagneticGrid.WilsonPatch.frame_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.link_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.joint_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.link_average
#print axioms XuGap.MagneticGrid.WilsonPatch.fixed_link_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.fixed_edge
#print axioms XuGap.MagneticGrid.WilsonPatch.frame_average

end XuGap.MagneticGrid.WilsonPatch
