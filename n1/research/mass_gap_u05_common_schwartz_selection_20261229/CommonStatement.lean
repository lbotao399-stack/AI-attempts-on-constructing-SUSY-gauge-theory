import XuGap.CommonPair
import XuGap.CommonCorr
import XuGap.CommonLabels

/-!
# The original fixed-trajectory compactness node

This is an implication from the proposed uniform bound, on exactly
the fixed lattice correlations. The bounds themselves are analytic
inputs. No continuum vacuum data enter this argument.
-/

noncomputable section
open LatticeGap GoT Filter Topology
namespace XuGap.CommonOS

variable {tr : Trajectory} (R : Renormalization tr)

def correlations : ArrayOf Label := fun i N _ V f => R.corr i N V f

theorem separate_corr : Separate (correlations R) :=
  ⟨fun i N _ f =>
    ⟨fun V j v w => corr_add R i N V f j v w, fun V j c v => corr_smul R i N V f j c v⟩,
   fun i N _ V f j g => corr_sub R i N V f j g⟩

theorem slab_implies {k : ℕ} (p : Cell k) :
    ∃ ρ ε : ℝ, 0 < ε ∧ ∀ f, Fits (slab p) f →
      (∀ j, tsupport (f j) ⊆ Metric.closedBall 0 ρ) ∧
      ∀ j j', j < j' → ∀ x ∈ tsupport (f j), ∀ y ∈ tsupport (f j'), x 0 + ε ≤ y 0 := by
  obtain ⟨ρ,ε,hε,hr,ht⟩ := slab_bounds p
  exact ⟨ρ,ε,hε,fun _ h => ⟨fun i => (h i).trans (hr i),fun i j hij x hx y hy =>
    ht i j hij x (h i hx) y (h j hy)⟩⟩

theorem double_bounds (h : Bounds R) : DoubleBounds (correlations R) := by
  intro k V p
  obtain ⟨ρ,ε,hε,hp⟩ := slab_implies p
  obtain ⟨C,s,hs⟩ := h k V ρ ε hε
  exact ⟨C,s,hs.mono fun _ hi => hi.mono fun _ hn => fun f hf =>
    hn f (hp f hf).1 (hp f hf).2⟩

theorem Iterates.canonical {X : ℕ → ℕ → ℂ} (h : Iterates X) :
    (∀ᶠ i in atTop, Tendsto (X i) atTop (𝓝 (limUnder atTop (X i)))) ∧
    Settles (fun i => limUnder atTop (X i)) := by
  obtain ⟨f,hf,⟨z,hz⟩⟩ := h
  refine ⟨hf.mono fun i hi => Settles.limit ⟨f i,hi⟩, z,hz.congr' ?_⟩
  exact hf.mono fun _ hi => hi.limUnder_eq.symm

theorem selected (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c)
    (hi : Both (correlations R) p c) : Nonempty (Selection R) := by
  let Y : ℕ → Schwinger := fun i => box (correlations R) c (p i)
  let S : Schwinger := fun k V f => limUnder atTop (fun i => Y i k V f)
  refine ⟨⟨p,c,hp,hc,S,Y,fun k V f hf => ?_⟩⟩
  have h := (hi k V f hf).canonical
  exact ⟨h.1,h.2.limit⟩

theorem compactness : LatticeGap.Compactness := by
  intro tr R h
  obtain ⟨B,hB,hb⟩ := label_span
  letI := hB.to_subtype
  obtain ⟨c,p,hc,hp,he⟩ := double_selection B (separate_corr R) hb (double_bounds R h)
  exact selected R p c hp hc he

#print axioms XuGap.CommonOS.correlations
#print axioms XuGap.CommonOS.separate_corr
#print axioms XuGap.CommonOS.slab_implies
#print axioms XuGap.CommonOS.double_bounds
#print axioms XuGap.CommonOS.Iterates.canonical
#print axioms XuGap.CommonOS.selected
#print axioms XuGap.CommonOS.compactness

end XuGap.CommonOS
