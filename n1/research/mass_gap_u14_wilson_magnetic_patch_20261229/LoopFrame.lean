import WilsonPatch.LinkChord
import WilsonPatch.Orbit

/-!
# Transport all four links before comparing the plaquette
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open scoped Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 Mat2 fundamental traceReal
  cutoffBump collar gaugeHaar linkMeasure plaquetteWeight)
open XuGap.ActualU1GaugeAdmissionU01 (fund_norm_one fundamental_chord_sq fund_inv fund_mul)
open XuGap.ActualU1GaugeContinuityU01 (fundamental_continuous cutoffBump_continuous)
open XuGap.ActualU2GaugeMass (collar_identity_positive)


open Finset
open XuGap.ActualFiniteSU2OverlapU01 (advance Link)
open XuGap.ActualMicroscopicRowsU01 (advance_comm)
variable {n : ℕ} [NeZero n] {δ : ℝ}

theorem four_cancel {G : Type} [Group G] (a b c d p q r s : G) :
    p*a*q⁻¹ * (q*b*r⁻¹) * (s*c*r⁻¹)⁻¹ * (p*d*s⁻¹)⁻¹ =
      p * (a*b*c⁻¹*d⁻¹) * p⁻¹ := by group

theorem plain_frame (A : Config n) (g : Sites n) (f : Face n) :
    route (fun _ => (1,1)) f (changeFrame 1 g A) =
      g f.1 * route (fun _ => (1,1)) f A * (g f.1)⁻¹ := by
  rcases f with ⟨x,i,j⟩
  simp only [route,changeFrame,east,north,west,south,endpoint,
    Pi.one_apply,mul_one,inv_one,one_mul,advance_comm x j i]
  exact four_cancel _ _ _ _ _ _ _ _

omit [NeZero n] in
theorem measurement (A : Config n) (m : A ∈ patch 1 δ) (l : Link n) :
    chord (A l) ≤ δ := by
  have a := (patch_mem _ _ _).mp m l
  rw [Pi.one_apply, norm_sub_rev] at a
  exact a.le

theorem four_chords (a b c d : SU2) (p : chord a ≤ δ) (q : chord b ≤ δ)
    (r : chord c ≤ δ) (s : chord d ≤ δ) : chord (a*b*c⁻¹*d⁻¹) ≤ 4*δ := by
  have t := chord_prod (a*b*c⁻¹) d⁻¹
  have u := chord_prod (a*b) c⁻¹
  rw [chord_inv] at t u
  linarith only [chord_prod a b,t,u,p,q,r,s]

theorem plain_near (A : Config n) (m : A ∈ patch 1 δ) (f : Face n) :
    chord (route (fun _ => (1,1)) f A) ≤ 4*δ := by
  simp only [route,one_mul,mul_one,inv_one]
  exact four_chords _ _ _ _ (measurement A m _) (measurement A m _)
    (measurement A m _) (measurement A m _)

theorem plain_shell (A : Config n) (g : Sites n)
    (m : changeFrame 1 g A ∈ patch 1 δ) (f : Face n) :
    chord (route (fun _ => (1,1)) f A) ≤ 4*δ := by
  have p := plain_near _ m f
  rwa [plain_frame,chord_conj] at p

#print axioms XuGap.MagneticGrid.WilsonPatch.four_cancel
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_frame
#print axioms XuGap.MagneticGrid.WilsonPatch.measurement
#print axioms XuGap.MagneticGrid.WilsonPatch.four_chords
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_near
#print axioms XuGap.MagneticGrid.WilsonPatch.plain_shell

end XuGap.MagneticGrid.WilsonPatch
