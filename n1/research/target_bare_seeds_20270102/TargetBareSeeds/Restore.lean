import TargetBareSeeds.Unfitted
import TargetBareSeeds.Restrict

/-! The same past auxiliary choices for the fitted polynomials compare the words containing all physical target insertions. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable {G : Seeds} (h : IsBare X G ι) {m : ℕ}
theorem erase_event (hc : IsCutoff c) (hp : 0 < p m)
    (s : marked p N c β Z G reference) {a : ℕ} {w : Fin a → Word X.R}
    (hw : ∀ i, placed (p m) (w i)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j, ‖X.value c β m n (starred X (w i) ++ w j) -
      direct p N c β G m n (reflectBare (words (erase h) (w i)) ++ words (erase h) (w j))‖ ≤ ε / 2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have e := erase_close h hc s _ (across hp (hw i) (hw j))
  filter_upwards [Metric.tendsto_nhds.mp e _ (half_pos he)] with n hn
  rw [dist_zero_right,append,erase_word] at hn
  exact hn.le

def restoreComparison (hc : IsCutoff c) (hp : 0 < p m)
    (s : marked p N c β Z G reference) (P : Plain p N c β G m) :
    X.WordComparison c β m where
  β' := P.b
  u := P.u
  M := P.μ
  W t n w := P.W t n (words (erase h) w)
  close := by
    intro a w v hw hv ε he
    obtain ⟨t,H⟩ := P.estimate a (fun i => words (erase h) (w i))
      (fun i => ⟨(separate _).mpr (hw i).1,(half _).mpr (hw i).2⟩) _ (half_pos he)
    refine ⟨t,?_⟩
    filter_upwards [H,erase_event h hc hp s (w := w) hw he] with n hn hg
    refine ⟨hn.1,hn.2.1,fun θ hθ i j => ?_⟩
    rw [starred_unique (X := X) (hv i)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add (hg i j) (hn.2.2 θ hθ i j)).trans_eq (add_halves _))

include h in
theorem plain_iff (hc : IsCutoff c) (hp : 0 < p m)
    (s : marked p N c β Z G reference) :
    Nonempty (X.WordComparison c β m) ↔ Nonempty (Plain p N c β G m) :=
  ⟨Nonempty.map (projectComparison h),Nonempty.map (restoreComparison h hc hp s)⟩

include h in
theorem plain_many (hc : IsCutoff c) (s : marked p N c β Z G reference) :
    (∀ φ T, StrictMono φ → bareLimit p N c β G φ T → many p T) ↔
    (∀ φ T, StrictMono φ → X.CutoffLimit c β φ T → many p T) :=
  (bare_many_iff h hc s).symm

end
end TargetBareSeeds

#print axioms TargetBareSeeds.erase_event
#print axioms TargetBareSeeds.restoreComparison
#print axioms TargetBareSeeds.plain_iff
#print axioms TargetBareSeeds.plain_many
