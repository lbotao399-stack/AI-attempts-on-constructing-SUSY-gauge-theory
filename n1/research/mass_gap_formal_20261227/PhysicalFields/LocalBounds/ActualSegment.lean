import LocalBounds.FullBlocks
import LocalBounds.InwardRays
import LocalBounds.LineOrbit

/-!
# Inward transport from the four physical component labels

For every strictly positive cutoff at most one and every finite log
segment the equality uses the actual eight ordered products. No
norm derivative of an unsmeared operator is an input.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
local notation "OpH" => H →L[ℂ] H

variable {x : ℕ → ℝ → physicalSite q z w}

theorem Compose.segment_bound (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x)
    (he : e ∈ Ioc (0:ℝ) 1) (b : ℝ) :
    ∃ A : ℝ, ∀ i, ∀ u ∈ Icc (0:ℝ) b, ∀ j,
      ‖siteBlock 0 x x e i (Real.exp (-u)) j‖ ≤ A := by
  have hfull := fun j => full_orbit (component_weak g hx j)
  have cont (i : Fin 8) (j : ℕ) :
      Continuous fun u => siteBlock 0 x x e i (Real.exp (-u)) j :=
    (smooth_words he.1 hfull hfull i j).comp continuous_neg
  choose a ha using fun i => full_bound loc hw hu hx he i (cont i) b
  obtain ⟨A,hA⟩ := (Set.finite_range a).bddAbove
  exact ⟨A,fun i u h j => (ha i u h j).trans (hA (mem_range_self i))⟩

theorem Compose.segment_start (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x)
    (he : e ∈ Ioc (0:ℝ) 1) :
    inwardU x e 0 = startWord v x x e := by
  obtain ⟨A,_,ha⟩ := inward_blocks loc hw hu hx 0
  have hc : cauchySix (separatedSix v x x) 1 e :=
    six_of_eight fun i => (ha i 1 (by simp [rayFloor]) e he).1
  refine inward_start he.1 (component_weak g hx) (full_cauchy loc hw hu hx he) ?_ ?_ hc
  · simp_rw [fun j => (hx j (1/2)).2.1]
    exact (site_cut_limit g q.positive _ he.1 _).cauchySeq
  · simp_rw [fun j => (hx j (-(1/2))).2.1]
    exact (site_cut_limit g q.positive _ he.1 _).cauchySeq

theorem Compose.segment_integral (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x)
    (he : e ∈ Ioc (0:ℝ) 1) (b : ℝ) (hb : 0 ≤ b) :
    startWord v x x e = inwardU x e b +
      (bareP g he.1.le z (∫ u in (0:ℝ)..b, inwardN x e u) +
       bareQ q he.1.le z (∫ u in (0:ℝ)..b, inwardM x e u)) := by
  obtain ⟨A,hA⟩ := segment_bound loc hw hu hx he b
  rw [← segment_start loc hw hu hx he]
  exact inward_integral he.1 (component_weak g hx) (full_cauchy loc hw hu hx he) b hb hA

#print axioms XuGap.Compose.segment_bound
#print axioms XuGap.Compose.segment_start
#print axioms XuGap.Compose.segment_integral
end XuGap
