import ExactContacts.Residue
import ExactContacts.Magnetic

/-!
# Resolvent residues in the positive spin block

These statements concern the actual matrix inverse at positive
mass. The limiting projection is the one defined by the kernel
of the massless magnetic overlap.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

variable {D : Op n}

def Reachable (D : Op n) := ∀ᶠ m in 𝓝[>] (0:ℝ),
  Resolvent D (deformed D m)⁻¹ m

theorem magnetic_reachable {U : Config n} {β : ℝ} (h : Magnetic.gaugeDensity β U ≠ 0) :
    Reachable (Magnetic.overlap U) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with m a b
  obtain ⟨F,r⟩ := massive_resolvent h a (le_of_lt b)
  rwa [Matrix.inv_eq_right_inv r.inverse]

omit [NeZero n] in
theorem Reachable.cross (r : Reachable D) : star D * (1-D) + star (1-D) * D = 0 :=
  r.exists.choose_spec.gw

omit [NeZero n] in
theorem Reachable.entry (r : Reachable D) (i j : Slot n) :
    Tendsto (fun m : ℝ => (m:ℂ) * (deformed D m)⁻¹ i j)
      (𝓝[>] (0:ℝ)) (𝓝 (zeroProjection D i j)) := by
  have h := residue r.cross (r.mono fun _ t => Matrix.isUnit_of_right_inverse t.inverse)
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp h

omit [NeZero n] in
theorem Reachable.gram_limit (r : Reachable D) {i j : Slot n} (a : Positive i) (b : Positive j) :
    Tendsto (fun m : ℝ => (m:ℂ) * gram D (deformed D m)⁻¹ m i j)
      (𝓝[>] (0:ℝ)) (𝓝 (zeroProjection D i j)) := by
  have z := ((Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).mul_const ((1 : Op n) i j)
  simp only [Complex.ofReal_zero,zero_mul] at z
  have e := (r.entry i j).sub z
  rw [sub_zero] at e
  refine e.congr' (r.mono fun m h => ?_)
  dsimp only
  rw [gram_entry h a b,Matrix.sub_apply,mul_sub]

omit [NeZero n] in
theorem Reachable.minor_limit (r : Reachable D) (p q : Point n) :
    Tendsto (fun m : ℝ => (m:ℂ)^2 * minor (gram D (deformed D m)⁻¹ m) p q)
      (𝓝[>] (0:ℝ)) (𝓝 (minor (zeroProjection D) p q)) := by
  have a := ((r.gram_limit (first_pos p) (first_pos p)).mul
    (r.gram_limit (first_pos q) (first_pos q))).sub
      ((r.gram_limit (first_pos q) (first_pos p)).mul (r.gram_limit (first_pos p) (first_pos q)))
  refine (a.sub ((r.gram_limit (first_pos q) (second_pos p)).mul
    (r.gram_limit (second_pos p) (first_pos q)))).congr' (.of_forall fun m => ?_)
  dsimp only [minor]
  ring

end ExactContacts.Marked
