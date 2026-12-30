import VirConj
import LoRealUniqueness

/-!
# Continuation in both variables of the reflection pairing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}

structure Charts (r : ℝ) (f : ι → ℝ → H) (F : ι → ℂ → H) : Prop where
  hol (i : ι) : DifferentiableOn ℂ (F i) (ball 0 (r/8))
  axis (i : ι) (x : ℝ) : |x| < r/8 → F i x = f i x

theorem shift (a : Charts r f F) (i : ι) {w : ℂ} (p : ‖w‖ < r/16) :
    DifferentiableOn ℂ (fun z => F i (z+w)) (ball 0 (r/16)) := by
  apply (a.hol i).comp (differentiable_id.add_const w).differentiableOn
  intro z h
  rw [mem_ball_zero_iff] at h ⊢
  change ‖z+w‖ < r/8
  linarith [norm_add_le z w]

theorem pair_real (k : Curves r f) (a : Charts r f F) (i j : ι) {x : ℝ} (p : |x| < r/16)
    {w : ℂ} (t : ‖w‖ < r/16) :
    ⟪f i x,F j w⟫_ℂ = ⟪f i 0,F j ((x:ℂ)+w)⟫_ℂ := by
  have s := k.pos
  have b : ‖(x:ℂ)‖ < r/16 := by simpa using p
  have h := (a.hol j).mono (ball_subset_ball (by linarith : r/16 ≤ r/8))
  rw [add_comm]
  refine LorentzReflect.uniqueness (by linarith : 0 < r/16)
    ((innerSL ℂ (f i x)).differentiable.comp_differentiableOn h)
    ((innerSL ℂ (f i 0)).differentiable.comp_differentiableOn (shift a j b)) ?_ (mem_ball_zero_iff.mpr t)
  intro y e
  change ⟪f i x,F j y⟫_ℂ = ⟪f i 0,F j ((y:ℂ)+x)⟫_ℂ
  have l : |y+x| < r/8 := by linarith [abs_add_le y x]
  rw [← ofReal_add,a.axis j _ l,a.axis j y (by linarith)]
  apply k.pair
  all_goals first | (apply abs_le.mp;linarith) | (exact ⟨by linarith, by linarith⟩) | ring

theorem pair (k : Curves r f) (a : Charts r f F) (i j : ι)
    {z w : ℂ} (u : ‖z‖ < r/16) (v : ‖w‖ < r/16) :
    ⟪F i (conj z),F j w⟫_ℂ = ⟪f i 0,F j (z+w)⟫_ℂ := by
  have p := k.pos
  have b := (left (a.hol i) (F j w)).mono (ball_subset_ball (by linarith : r/16 ≤ r/8))
  refine LorentzReflect.uniqueness (by linarith : 0 < r/16) b
    ((innerSL ℂ (f i 0)).differentiable.comp_differentiableOn (shift a j v))
    ?_ (mem_ball_zero_iff.mpr u)
  intro x e
  rw [conj_ofReal,a.axis i x (by linarith)]
  exact pair_real k a i j e v

#print axioms VirtualRotation.Charts
#print axioms VirtualRotation.shift
#print axioms VirtualRotation.pair_real
#print axioms VirtualRotation.pair
end VirtualRotation
