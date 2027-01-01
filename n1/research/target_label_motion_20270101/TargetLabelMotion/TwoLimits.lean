import TargetLabelMotion.Separation

/-! The ordered two limits retain linearity with arbitrary fixed spectators.
The inner threshold may depend on the outer index. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section
open Filter
open scoped Topology SchwartzMap

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}

/-- The first coordinate is the period index, the second the cutoff index. -/
abbrev stages : Filter (ℕ × ℕ) := atTop.curry atTop

theorem stages_neBot : stages.NeBot := by
  refine ⟨fun h => ?_⟩
  have hf : (∅ : Set (ℕ × ℕ)) ∈ stages := by rw [h]; exact Filter.mem_bot
  obtain ⟨_,e⟩ := (mem_curry_iff.mp hf).exists
  exact (e.exists.choose_spec : False)

theorem ordered_value (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    {w : Word X.R} (hw : Disjoined w) :
    Tendsto (fun t : ℕ × ℕ => X.value c β (ψ t.1) (φ t.2) w) stages (𝓝 (W w)) := by
  intro s hs
  obtain ⟨u,hu,ho,hwu⟩ := mem_nhds_iff.mp hs
  apply mem_curry_iff.mpr
  filter_upwards [(hW w hw).eventually (ho.mem_nhds hwu),
    eventual_separation hp hw] with i hi hsep
  exact (hS (ψ i) w hsep).eventually (Filter.mem_of_superset (ho.mem_nhds hi) hu)

theorem limiting_row (hc : IsCutoff c) (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (q : Slot X.R) : ∃ L : X.R →ₗ[ℂ] ℂ, ∀ r, W (q.fill r) = L r := by
  haveI := stages_neBot
  choose L hL using fun (i n : ℕ) => cutoff_row (X := X) (β := β) hc (ψ i) (φ n) q
  have t : ∀ r, Tendsto (fun k : ℕ × ℕ => L k.1 k.2 r) stages (𝓝 (W (q.fill r))) :=
    fun r => (ordered_value hp hS hW (q.disjoint r)).congr fun i => hL i.1 i.2 r
  refine ⟨{ toFun := fun r => W (q.fill r)
            map_add' := ?_
            map_smul' := ?_ }, fun r => rfl⟩
  · intro x y
    exact tendsto_nhds_unique (t (x+y)) (((t x).add (t y)).congr fun i => (map_add _ x y).symm)
  · intro z x
    exact tendsto_nhds_unique (t (z • x)) (((t x).const_smul z).congr fun i => (map_smul _ z x).symm)

end
end TargetLabelMotion

#print axioms TargetLabelMotion.ordered_value
#print axioms TargetLabelMotion.limiting_row
