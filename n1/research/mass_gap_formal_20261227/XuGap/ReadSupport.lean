import XuGap.WilsonCharges

/-!
# Restriction to one physical length

Coherence and both time columns only use positive cutoffs. The
reference energy can therefore be fixed after the inner variations.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Ω : H} {e : GapScale}
    {D B A : ℝ → H →L[ℂ] H} {m k n : ℕ} {C K L : ℝ}
    {f : TimeTest} {p : Bool} {r : ℝ}
    {h : SliceGrowth D m C} {g : SliceGrowth B k K} {a : SliceGrowth A n L}
variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {Z : ContinuumSector J Λ ι}
variable {u : WeylPair} {R : ℝ} {Y : GapScale → ℝ → H →L[ℂ] H}

theorem ShortSupport.congr (d : ShortSupport Z e r p D) (h : ∀ c, 0 < c → D c = A c) :
    ShortSupport Z e r p A := by
  obtain ⟨m,K,w,_⟩ := d.2
  have t : SliceGrowth A m K := ⟨w.nonneg,fun j => by
    rw [← h _ (by positivity : 0 < 1+(j:ℝ))]
    exact w.poly j⟩
  refine ShortSupport.limit (Y := fun _ => D) (fun _ => d) (fun _ => w) t ?_
  intro c hc
  rw [← h c hc]
  exact tendsto_const_nhds

theorem InnerSupport.congr (d : InnerSupport Z e r u D) (h : ∀ c, 0 < c → D c = A c) :
    InnerSupport Z e r u A := by
  exact ⟨d.1.congr (fun c hc => by simp only [variationSlice,h c hc]),
    d.2.congr (fun c hc => by simp only [variationSlice,h c hc])⟩

theorem InnerSupport.sub (a : InnerSupport Z e r u A) (d : InnerSupport Z e r u D) :
    InnerSupport Z e r u (A-D) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using a.add (d.smul (-1))

theorem UniformSlice.short_support (d : UniformSlice Z r p Y)
    (hr : r+columnBump.rOut ≤ R) (e : GapScale) :
    ShortSupport Z e R p (Y e) := by
  obtain ⟨_,_,h⟩ := d
  obtain ⟨w⟩ := h e
  exact ⟨w.compatible,_,_,w.growth,w.approx.localized w.growth columnBump hr⟩

theorem InnerSlices.short_support (d : InnerSlices Z r u Y)
    (hr : r+columnBump.rOut ≤ R) (e : GapScale) :
    InnerSupport Z e R u (Y e) :=
  ⟨d.left.short_support hr e,d.right.short_support hr e⟩

#print axioms XuGap.ShortSupport.congr
#print axioms XuGap.InnerSupport.congr
#print axioms XuGap.InnerSupport.sub
#print axioms XuGap.UniformSlice.short_support
#print axioms XuGap.InnerSlices.short_support

end XuGap
