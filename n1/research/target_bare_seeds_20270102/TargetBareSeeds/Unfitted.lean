import TargetBareSeeds.Retract
import TargetBareSeeds.Batch

/-! The bare comparison uses only the fitted polynomials and the original auxiliary measure. The insertion maps, constant signs and vacuum are unchanged. -/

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
open TargetReconstruction.Periodic
def reflectBare (w : Word Bare) : Word Bare :=
  (w.map fun e => (TargetBareClover.maps.j e.1, mirrorT 3 e.2)).reverse

theorem erase_word (w : Word X.R) :
    words (erase h) (starred X w) = reflectBare (words (erase h) w) := by
  simp only [starred,reflectBare,words,List.map_reverse,List.map_map,Function.comp_def,
    conjugate,erase_star]

include h in
theorem bare_word (w : Word Bare) :
    words ι (reflectBare w) = starred X (words ι w) := by
  have e (v : Bare) : X.θ • ι v = ι (TargetBareClover.maps.j v) :=
    h.adjoint _ _ ((TargetBareClover.maps.reflected _ _).mpr rfl)
  simp only [starred,reflectBare,words,List.map_reverse,List.map_map,Function.comp_def,conjugate,e]

theorem erase_factor {g : X.R → Input} (e : ∀ r, evaluate X ι (g r) = r) :
    replace reference ∘ g = erase h := by
  funext r
  rw [Function.comp_apply,← erase_eval h,e]

def direct (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (G : Seeds) (m n : ℕ) (w : Word Bare) : ℂ :=
  bareValue (p m) (β m n) c (N m n) (G m n) w

theorem erase_close (hc : IsCutoff c) (s : marked p N c β Z G reference)
    (w : Word X.R) (hw : Separate (p m) w) :
    close (fun n => X.value c β m n w)
      (fun n => direct p N c β G m n (words (erase h) w)) := by
  obtain ⟨g,e⟩ := section_exists h
  have H := recover h hc s g e m w hw
  rw [erase_factor h e] at H
  exact H

structure Plain (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (G : Seeds) (m : ℕ) where
  b : ℕ → ℕ → ℝ
  u : ℕ → ℕ → ℝ
  μ : ℕ → ℕ → ℝ
  W : ℕ → ∀ n, Word Bare → Obs (N m n)
  estimate : ∀ (a : ℕ) (w : Fin a → Word Bare), (∀ i, placed (p m) (w i)) →
    ∀ ε > 0, ∃ t, ∀ᶠ n in atTop, 0 ≤ u t n ∧ (∀ i, InPast (W t n (w i))) ∧
      ∀ θ, IsMirror θ → ∀ i j,
        ‖direct p N c β G m n (reflectBare (w i) ++ w j) -
         bracket (b t n) c (u t n) (μ t n) θ (W t n (w i)) (W t n (w j))‖ ≤ ε

include h in
def projectComparison (P : X.WordComparison c β m) : Plain p N c β G m where
  b := P.β'
  u := P.u
  μ := P.M
  W t n w := P.W t n (words ι w)
  estimate := by
    intro a w hw ε he
    have e := batch P (fun i => words ι (w i))
      (fun i => ⟨(separate _).mpr (hw i).1,(half _).mpr (hw i).2⟩) he
    simpa only [← bare_word h, ← append, polynomials h,direct] using e

end
end TargetBareSeeds

#print axioms TargetBareSeeds.reflectBare
#print axioms TargetBareSeeds.erase_word
#print axioms TargetBareSeeds.bare_word
#print axioms TargetBareSeeds.erase_factor
#print axioms TargetBareSeeds.direct
#print axioms TargetBareSeeds.erase_close
#print axioms TargetBareSeeds.Plain
#print axioms TargetBareSeeds.projectComparison
