import TargetFree.Comparison

/-! The non-scalar conclusion is stronger than independence in the quotient by zero readings. -/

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

variable {f g : Test} {u : Labels → Bare} {A : Matrix Labels Labels ℂ}

theorem sum_detects {I : Type} [Fintype I] {E : Type} [AddCommGroup E] [Module ℂ E]
    {v : I → E} {J : Type} (Q : E →ₗ[ℂ] (J → ℂ))
    (h : LinearIndependent ℂ (fun i => Q (v i))) (a : I → ℂ) :
    (∀ j, Q (∑ i, a i • v i) j = 0) ↔ a = 0 := by
  constructor
  · intro e
    have c : Q (∑ i, a i • v i) = 0 := funext e
    simp only [map_sum,map_smul] at c
    exact funext (Fintype.linearIndependent_iff.mp h a c)
  · rintro rfl j
    simp

theorem thirty (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (s : Separated f g) (v : Labels → Bare) (hu : IsUnit (sheet W ι f g u (change v A)))
    (a : Labels → ℂ) :
    (∀ i, W [(ι (u i),f),(ι (∑ j, a j • v j),g)] =
      W [(ι (u i),f)] * W [(ι (∑ j, a j • v j),g)]) ↔ a = 0 := by
  conv_lhs => enter [i]; rw [← sub_eq_zero]
  exact sum_detects (v := v) (observe hc hp hS hW ι s u)
    (unmix hc hp hS hW s v hu).1 a

theorem twenty_six (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (s : Separated f g)
    (hu : IsUnit (sheet W ι f g u (change (columns ref spinPair) A)))
    (a : Index → ℂ) :
    (∀ i, W [(ι (u i),f),(X.b (expand a),g)] =
      W [(ι (u i),f)] * W [(X.b (expand a),g)]) ↔ a = 0 := by
  let Q := (pairing W s (ι ∘ u)).comp ((projection hc hp hS hW).comp X.b)
  conv_lhs => enter [i]; rw [← sub_eq_zero]
  exact sum_detects (v := fun l : Index => unit l) Q
    (target_rank hc hp hS hW mono hn s hu) a

end
end TargetFree

#print axioms TargetFree.sum_detects
#print axioms TargetFree.thirty
#print axioms TargetFree.twenty_six
