import TargetFree.Rebase
import TargetFree.Chiral

/-! A lattice-only sufficient input for the 26-column determinant. No reconstruction or adjoint law is one of its premises. -/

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

def short (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) (φ ψ : ℕ → ℕ)
    (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Prop :=
  ∃ σ : ℂ, σ ≠ 0 ∧ ∃ d : ℝ, 0 < d ∧ ∀ F G : Tests,
    ∀ hf : ∀ i, ProfileAt d (front i) (F i), ∀ hg : ∀ j, ProfileAt d (back j) (G j),
    (∀ i j, Separated (F i) (G j)) →
    ∀ ε : ℝ, 0 < ε → ∃ z : Space, ∃ t : ℝ, ∃ ht : 0 < t,
      ∃ (u : Panel → Bare) (A : Matrix Labels Labels ℂ), seen p N c β mix φ ψ
        (smaller F (fun i => compact_of_profile (hf i)) z ht)
        (smaller G (fun j => compact_of_profile (hg j)) z ht)
        u (change (columns ref spinPair) A) (freeSheet σ F G) ε

theorem two_point (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (sd : short p N c β mix φ ψ ref) :
    ∃ (F G : Tests) (sep : ∀ i j, Separated (F i) (G j)) (u : Panel → Bare)
      (j : GroupIndex), distinguishes (X := X) W ι F u (G j) ∧
      ∃ q : Index → Panel, Function.Injective q ∧
        test p N c β mix ref φ ψ (pureSlots sep u j ∘ q) := by
  obtain ⟨σ,hs,d,hd,hcpr⟩ := sd
  obtain ⟨F,G,hf,hg,sep,unit⟩ := six_tests hs hd
  obtain ⟨ε,he,good⟩ := room unit
  obtain ⟨z,t,ht,u,A,hit⟩ := hcpr F G hf hg sep (ε/2) (half_pos he)
  have ord := smaller_separated (fun i => compact_of_profile (hf i))
    (fun i => compact_of_profile (hg i)) sep z ht
  obtain ⟨a,b,hu⟩ := finite_comparison h hp hS hW ord he good hit
  exact ⟨_,_,ord,u,(simultaneous h hc hp hS hW mono hn ord hu).2⟩

theorem fixed_panel (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (sd : short p N c β mix φ ψ ref) :
    ∃ q : Index → Slot Bare, test p N c β mix ref φ ψ q := by
  obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := two_point h hc hp hS hW mono hn sd
  exact ⟨_,ht⟩

theorem faithful (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (sd : short p N c β mix φ ψ ref) :
    ∀ u, projection hc hp hS hW (X.b u) = 0 → X.b u = 0 :=
  (exact_rank h hc hp hS hW mono hn).mpr (fixed_panel h hc hp hS hW mono hn sd)

end
end TargetFree

#print axioms TargetFree.short
#print axioms TargetFree.two_point
#print axioms TargetFree.fixed_panel
#print axioms TargetFree.faithful
