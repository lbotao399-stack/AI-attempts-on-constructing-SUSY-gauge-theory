import TargetLabelMotion.Replace
import TargetLabelMotion.TwoLimits

/-! Transfer a whole finite test to the reference array.
All substitutions take place after the same two ordered limits. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem reference_row (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (q : Slot X.R) (u : Field → ℂ) :
    W (q.fill (X.b u)) = W (q.fill (ι (ref u))) := by
  let r := X.b u - ι (ref u)
  have he : W (q.fill r) = 0 := by
    refine tendsto_nhds_unique (hW _ (q.disjoint r)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventual_separation hp (q.disjoint r)] with i hi
    exact (hn φ S mono hS (ψ i) u q.left q.right q.f hi).symm
  obtain ⟨L,hL⟩ := limiting_row hc hp hS hW q
  rw [hL, hL]
  exact sub_eq_zero.mp ((map_sub L _ _).symm.trans ((hL r).symm.trans he))

theorem all_spectators (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    ∃ g : X.R → Bare, ∀ (q : Slot X.R) r, W ((q.map (ι ∘ g)).fill r) = W (q.fill r) := by
  choose u v e using h.labels
  let g : X.R → Bare := fun r => ref (u r) + v r
  have a : ∀ (q : Slot X.R) r, W (q.fill ((ι ∘ g) r)) = W (q.fill r) := by
    intro q r
    have eq := reference_row hc hp hS hW mono hn q (u r)
    obtain ⟨L,hL⟩ := limiting_row hc hp hS hW q
    rw [hL, hL] at eq ⊢
    change L (ι (ref (u r) + v r)) = L r
    simpa only [map_add, eq] using (congrArg L (e r)).symm
  refine ⟨g,fun q r => ?_⟩
  have b := relabel_all a [] (q.fill r) (by simpa using q.disjoint r)
  rw [← a _ r, Slot.fill_map]
  simpa only [List.nil_append] using b

theorem reference_panel (h : IsBare X mix ι) (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref) :
    ∃ g : X.R → Bare, ∀ (q : Slot X.R) u,
      W (relabel ι ((q.map g).fill (ref u))) = W (q.fill (X.b u)) := by
  obtain ⟨g,hg⟩ := all_spectators h hc hp hS hW mono hn
  refine ⟨g,fun q u => ?_⟩
  rw [← Slot.fill_map,Slot.map_map,hg,reference_row hc hp hS hW mono hn]

end
end TargetLabelMotion

#print axioms TargetLabelMotion.reference_row
#print axioms TargetLabelMotion.all_spectators
#print axioms TargetLabelMotion.reference_panel
