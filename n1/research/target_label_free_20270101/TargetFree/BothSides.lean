import TargetFree.Leading
import TargetFree.ShortDistance

/-! In either slot the thirty original directions can be distinguished from a scalar. The first slot uses its own specified change of fields. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

variable {F G : Tests} {a b : Panel → ℂ} {A B : Matrix Labels Labels ℂ}
    {u v : Labels → Bare}

def repeatLeft (v : Labels → Bare) : Panel → Bare := fun i => v i.2

theorem first_nonconstant (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (sep : ∀ i j, Separated (F i) (G j))
    (hu : IsUnit (subtracted W ι F G (repeatLeft (change u B)) v a b)) :
    IsUnit B ∧ ∃ i : GroupIndex, ∀ t : Labels → ℂ,
      (∀ j : Panel, W [(ι (∑ k, t k • u k),F i),(ι (v j.2),G j.1)] =
        W [(ι (∑ k, t k • u k),F i)] * W [(ι (v j.2),G j.1)]) ↔ t = 0 := by
  obtain ⟨i,hi⟩ := first_block hu
  let Q := (firstRows W sep (ι ∘ v) i).comp ((projection hc hp hS hW).comp ι)
  obtain ⟨hl,hb⟩ := unmix_long Q u B hi
  refine ⟨hb,i,fun t => ?_⟩
  conv_lhs => enter [j]; rw [← sub_eq_zero]
  exact sum_detects (v := u) Q hl t

theorem last_nonconstant (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (sep : ∀ i j, Separated (F i) (G j))
    (hu : IsUnit (subtracted W ι F G (repeatLeft u) (change v A) a b)) :
    IsUnit A ∧ ∃ j : GroupIndex, ∀ t : Labels → ℂ,
      (∀ i : Panel, W [(ι (u i.2),F i.1),(ι (∑ k, t k • v k),G j)] =
        W [(ι (u i.2),F i.1)] * W [(ι (∑ k, t k • v k),G j)]) ↔ t = 0 := by
  obtain ⟨j,_,hj⟩ := a_block hu
  let Q := (connectedRows W ι sep (repeatLeft u) j).comp ((projection hc hp hS hW).comp ι)
  obtain ⟨hl,ha⟩ := unmix_long Q v A hj
  refine ⟨ha,j,fun t => ?_⟩
  conv_lhs => enter [i]; rw [← sub_eq_zero]
  exact sum_detects (v := v) Q hl t

theorem first_target (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (sep : ∀ i j, Separated (F i) (G j))
    (hu : IsUnit (subtracted W ι F G (repeatLeft (change (columns ref spinPair) B)) v a b)) :
    ∃ i : GroupIndex, ∀ t : Index → ℂ,
      (∀ j : Panel, W [(X.b (expand t),F i),(ι (v j.2),G j.1)] =
        W [(X.b (expand t),F i)] * W [(ι (v j.2),G j.1)]) ↔ t = 0 := by
  obtain ⟨i,hi⟩ := first_block hu
  let Q := firstRows W sep (ι ∘ v) i
  have li := (restore (A := B) hc hp hS hW mono hn Q hi).1
  refine ⟨i,fun t => ?_⟩
  conv_lhs => enter [j]; rw [← sub_eq_zero]
  exact sum_detects (v := fun l : Index => unit l)
    (Q.comp ((projection hc hp hS hW).comp X.b)) li t

end
end TargetFree

#print axioms TargetFree.repeatLeft
#print axioms TargetFree.first_nonconstant
#print axioms TargetFree.last_nonconstant
#print axioms TargetFree.first_target
