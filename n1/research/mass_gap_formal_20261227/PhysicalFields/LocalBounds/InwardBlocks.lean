import LocalBounds.InwardFamily
import LocalBounds.TimeSites
import LocalBounds.FinalInput

/-!
# Unfiltered products uniformly on each inward segment

Use the very same ordered pairs and the regularization tail proved
above. The bound depends on the lower separation floor and makes no
uniform claim at coincident points.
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

theorem Compose.inward_blocks (loc : F.Local g q.positive t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents F ℓ v x) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 8), ∀ r : ℝ, rayFloor n ≤ r → ∀ e ∈ Ioc (0:ℝ) 1,
      CauchySeq (siteBlock v x x e i r) ∧ ∀ j, ‖siteBlock v x x e i r (n+j)‖ ≤ M := by
  let W (a : InwardSpread n) (j : ℕ) := siteWord v x x a.1 a.2 (n+j)
  let G := inwardFamily g q.positive F loc ℓ hw hu n
  let c := fun _ : Bool => smallTime innerTime n
  have hW (a : InwardSpread n) (j : ℕ) : (W a j).act = (G a).smoothWord
      (fun i => timeDilate (timeBump (c i)) (2^j)) [false,true] := by
    change (firstSite v (x (n+j) (a.2.val/2)) a.1).act *
      (secondSite v (x (n+j) (-(a.2.val/2))) a.1).act = _
    rw [first_component F ℓ hx,second_component F ℓ hx]
    simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,c,small_shift]
    rfl
  obtain ⟨M,hM,h⟩ := unit_words (physical_pieces s) G
    ((Chart.cost_nonneg _).trans (site_cost F ℓ 0)) [false,true] (by decide) c
    (inwardAverage g q.positive F loc ℓ hw hu n)
    (inward_average g q.positive F loc ℓ hw hu n) W hW
  refine ⟨M,hM,?_⟩
  intro i r hr a ha
  obtain ⟨hc,hu⟩ := h (i,⟨r,hr⟩) a ha
  refine ⟨?_,hu⟩
  obtain ⟨Y,hy⟩ := cauchySeq_tendsto_of_complete hc
  have hl : Tendsto (fun j => siteBlock v x x a i r (n+j)) atTop (𝓝 Y) := hy
  have hl' : Tendsto (siteBlock v x x a i r) atTop (𝓝 Y) :=
    (tendsto_add_atTop_iff_nat n).mp (by simpa only [add_comm] using hl)
  exact hl'.cauchySeq

theorem Compose.prefix_bound {B : Type*} [NormedAddCommGroup B] (f : ℕ → ℝ → B)
    (hf : ∀ j, Continuous (f j)) {b : ℝ} (n : ℕ)
    (tail : ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) b, ∀ j : ℕ, ‖f (n+j) t‖ ≤ M) :
    ∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) b, ∀ j : ℕ, ‖f j t‖ ≤ M := by
  induction n with
  | zero => simpa only [zero_add] using tail
  | succ n ih =>
    obtain ⟨M,hM⟩ := tail
    obtain ⟨A,hA⟩ := (show IsCompact (Icc (0:ℝ) b) from isCompact_Icc).bddAbove_image
       (hf n).norm.continuousOn
    apply ih
    refine ⟨max A M,?_⟩
    intro t ht j
    cases j with
    | zero =>
      rw [add_zero]
      exact (hA ⟨t,ht,rfl⟩).trans (le_max_left _ _)
    | succ j =>
      rw [show n + j.succ = n.succ + j by omega]
      exact (hM t ht j).trans (le_max_right _ _)

#print axioms XuGap.Compose.inward_blocks
#print axioms XuGap.Compose.prefix_bound
end XuGap
