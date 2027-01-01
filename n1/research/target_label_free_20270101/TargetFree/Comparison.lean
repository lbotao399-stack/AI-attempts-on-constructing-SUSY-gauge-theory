import TargetFree.SmallPanel

/-! Pointwise rank transfer from the thirty normalized columns to the target. -/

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

def sheet {R : Type} (W : Word R → ℂ) (ι : Bare → R) (f g : Test)
    (u v : Labels → Bare) : Matrix Labels Labels ℂ :=
  Matrix.of fun i j => W [(ι (u i),f),(ι (v j),g)] - W [(ι (u i),f)] * W [(ι (v j),g)]

def observe (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (ι : Bare →ₗ[ℂ] X.R) (s : Separated f g) (u : Labels → Bare) :
    Bare →ₗ[ℂ] (Labels → ℂ) :=
  ((pairing W s (ι ∘ u)).comp (projection hc hp hS hW)).comp ι

theorem unmix (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (s : Separated f g) (v : Labels → Bare)
    (hu : IsUnit (sheet W ι f g u (change v A))) :
    LinearIndependent ℂ (fun j => observe hc hp hS hW ι s u (v j)) ∧ IsUnit A := by
  let Q := observe hc hp hS hW ι s u
  change IsUnit (responses Q (change v A)) at hu
  rw [responses_mul,IsUnit.mul_iff] at hu
  exact ⟨Matrix.mulVec_injective_iff.mp (Matrix.mulVec_injective_of_isUnit hu.1),hu.2⟩

theorem target_rank (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (s : Separated f g)
    (hu : IsUnit (sheet W ι f g u (change (columns ref spinPair) A))) :
    LinearIndependent ℂ (fun l : Index => fun i =>
      connected W f g (ι (u i)) (X.b (unit l))) := by
  have e := keep_target ref spinPair (observe hc hp hS hW ι s u)
    (unmix hc hp hS hW s (columns ref spinPair) hu).1
  let Q := pairing W s (ι ∘ u)
  change LinearIndependent ℂ (fun l : Index => Q (projection hc hp hS hW (X.b (unit l))))
  simp only [projected hc hp hS hW mono hn]
  exact e

theorem get_panel (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (s : Separated f g)
    (hu : IsUnit (sheet W ι f g u (change (columns ref spinPair) A))) :
    ∃ q : Index → Rows, Function.Injective q ∧
      test p N c β mix ref φ ψ (menu s u ∘ q) :=
  select_pairs h hc hp hS hW mono hn s u (target_rank hc hp hS hW mono hn s hu)

end
end TargetFree

#print axioms TargetFree.sheet
#print axioms TargetFree.observe
#print axioms TargetFree.unmix
#print axioms TargetFree.target_rank
#print axioms TargetFree.get_panel
