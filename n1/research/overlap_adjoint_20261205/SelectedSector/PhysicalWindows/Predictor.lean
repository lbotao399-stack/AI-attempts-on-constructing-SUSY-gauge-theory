import PhysicalWindows.Entries
import PhysicalWindows.Flat

/-! The signed four-edge curl and full root-restored frame average are the precise flat coefficient rows. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
  ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851 ActualNativeFlatPatchGap851
  ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
open Sprint19 ActualFullGramEnergy851
variable {n : ℕ} [NeZero n] {B Kf Kc Kt : ℕ} {I F : Type}
variable {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

def face (p : CurlRead n) (a : Cochain n) := curl a p.1 p.2.1 p.2.2

theorem face_entries (p : CurlRead n) : entries (face p) :=
  (((entries.at_link _).add (entries.at_link _)).sub (entries.at_link _)).sub
    (entries.at_link _)

theorem step_entries (x : Site n) (s : Step) : entries (fun a => stepVal a x s) := by
  rcases s with j|j
  · exact entries.at_link _
  simpa only [neg_one_mul,stepVal] using (entries.at_link (retreat x j,j)).scale (-1)

theorem signed_entries (x : Site n) (p : List Step) : entries (fun a => sumSigned a x p) := by
  induction p generalizing x with
  | nil => exact entries.zero
  | cons s p ih => exact (step_entries x s).add (ih _)

theorem frame_entries {S J : Type} [Fintype S] [Fintype J] (site : S → Site n)
    (path : S → S → J → List Step) (w : J → ℝ) (x : S) :
    entries (fun a => frameResponse site path w a x) := by
  have t := entries.sum (fun y => entries.sum (fun j =>
    (signed_entries (site x) (path x y j)).scale (w j)))
  simpa only [frameResponse,neg_div,neg_mul,inv_mul_eq_div] using
    t.scale (-(Fintype.card S : ℝ)⁻¹)

theorem Stencil.entries (h : Stencil active B Kf Kc Kt e P Q) : entries Q := by
  cases h with
  | inside base root p q hp hq ha hb ht hl => exact entries.zero
  | crossing site site' path path' w w' hw0 hw'0 hw hw' he he' root root' left right
      conn weight hweight0 hweight hc base p q hp hq ha hb hlen hlen' hclen htlen hl =>
    exact entries.sum fun i => (((frame_entries site path w (left i)).sub
      (frame_entries site path w root)).add (signed_entries _ (conn i)) |>.sub
      ((frame_entries site' path' w' (right i)).sub (frame_entries site' path' w' root'))).scale
      (weight i)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.face
#print axioms XuGap.PhysicalWindows.face_entries
#print axioms XuGap.PhysicalWindows.step_entries
#print axioms XuGap.PhysicalWindows.signed_entries
#print axioms XuGap.PhysicalWindows.frame_entries
#print axioms XuGap.PhysicalWindows.Stencil.entries
