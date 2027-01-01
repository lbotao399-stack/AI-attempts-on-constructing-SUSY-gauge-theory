import TargetScheduleSuffix.Alignment

/-! The K-step parameter change on the whole smaller window. Its inverse exists, has the indicated direction and identifies the trajectories, including both end points. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

def roomFor (x D H : ℝ) : Prop :=
  4 * H ≤ radius x / 64 ∧ radius x / 16 + H + D / 4 ≤ radius x ∧
  D ≤ 4 * scale x ^ 30

variable {A B} {D μ b H : ℝ}

theorem physical_offset (a : Aligned A B D μ b) (d : 0 ≤ D)
    (w : b + 2 ≤ μ) (top : μ + b + 1 ≤ H) (r : roomFor A.x D H) :
    offset A B H ∧ ∀ t : ℝ, domain B t → 1 ≤ changeAt A B t - t :=
  front A B a.base a.loop (total_front a d r.2.2) w top

theorem identified (h : Relates A B) (a : Aligned A B D μ b) (d : 0 ≤ D)
    (w : b + 2 ≤ μ) (top : μ + b + 1 ≤ H) (r : roomFor A.x D H)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ radius A.x / 16) :
    (changeAt A B t - t ∈ Icc 1 H) ∧
    tail K (fit B t) = fit A (changeAt A B t) ∧ terminal A (changeAt A B t) = terminal B t := by
  have nn := (norm_nonneg _).trans a.loop
  have rad := A.price.pos 0
  rw [before a] at rad
  obtain ⟨p,u⟩ := physical_offset a d w top r
  have j := r.1
  have q := r.2.1
  have dt := real_domain B (le_refl (0:ℝ)) (by rw [a.init]; linarith : radius A.x/16 ≤ B.r 0/8)
    (show t ∈ Icc 0 (radius A.x/16) from ⟨t0,t1⟩)
  have y : changeAt A B t - t ≤ H := (exact_bounds A B dt).2.trans p.2
  have g := shared (w:=radius A.x/16) a d (by linarith) (by linarith)
  have ok := admits A B g (by rw [abs_of_nonneg t0]; exact t1) dt
  have z := u t dt
  have k : changeAt A B t ∈ Icc 0 (A.r 0 / 8) := by
    rw [before a]; constructor <;> linarith
  have da := real_domain A (le_refl (0:ℝ)) le_rfl k
  exact ⟨⟨z,y⟩,along A B h dt ok da,terminal_eq A B h dt ok da⟩

theorem paired (h : Relates A B) (a : Aligned A B D μ b) (d : 0 ≤ D)
    (w : b + 2 ≤ μ) (top : μ + b + 1 ≤ H) (r : roomFor A.x D H)
    {l u δ : ℝ} (lo : 0 ≤ l) (hi : u ≤ radius A.x / 64) (e : δ ∈ Icc (l+H) u) :
    ∃ t ∈ Icc (δ-H) (δ-1), t ∈ Icc l u ∧ changeAt A B t = δ ∧
      tail K (fit B t) = fit A δ ∧ terminal A δ = terminal B t := by
  have nn := (norm_nonneg _).trans a.loop
  have rad := A.price.pos 0
  rw [before a] at rad
  have e' := r.2.1
  have o := physical_offset a d w top r
  obtain ⟨t,ut,it,atδ,st,te⟩ := shift A B h lo
    (by rw [before a]; linarith) (by rw [a.init]; linarith)
    (shared a d (by linarith) (by linarith)) o.1 (by linarith) e
  have k := o.2 t (real_domain B lo (by rw [a.init]; linarith) it)
  exact ⟨t,⟨ut.1,by linarith⟩,it,atδ,st,te⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.roomFor
#print axioms TargetScheduleSuffix.physical_offset
#print axioms TargetScheduleSuffix.identified
#print axioms TargetScheduleSuffix.paired
