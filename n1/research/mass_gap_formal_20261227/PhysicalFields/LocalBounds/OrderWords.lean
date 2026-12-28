import LocalBounds.ShellOrder
import LocalBounds.WordBounds
import LocalBounds.InwardFamily

/-!
# One exterior energy degree for shrinking spacelike windows

The time mollifier may depend on the window. Each actual product has
a bound at every dyadic stage after shifting to that window.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {P : Point s} {f : TimeTest} {ξ η : ℝ → Spacetime} {i : ℕ}

variable {A' B' : Ops D}

theorem Compose.word_order (s : Sector D) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    {ι : Type*} (l : List ι) (hl : l.Nodup) :
    ∃ d : ℕ, ∀ b : ContDiffBump (0:ℝ), ∃ K : ℝ,
      ∀ (T : SeparatedFields ι s.pieces n C b) (c : ι → ContDiffBump (0:ℝ))
      (R : ℕ → SeparatedFields ι s.pieces n C b),
      (∀ j i, TimeAverageOf ((R j).field i) (T.field i)
        (timeDilate (timeBump (c i)) (2^j))) →
      ∀ U : ℕ → Ops D, (∀ j, (U j).act = T.smoothWord
        (fun i => timeDilate (timeBump (c i)) (2^j)) l) → wholeBounds s U K d := by
  obtain ⟨d,hd⟩ := common_order s.pieces n hc l hl
  refine ⟨d,fun b => ?_⟩
  obtain ⟨K,hK,h⟩ := hd b
  refine ⟨K,?_⟩
  intro T c R avg U value
  obtain ⟨_,_,hg⟩ := all_words (fun _ : Unit => T) hc l hl c (fun _ => R)
    (fun _ => avg) (fun _ => U) (fun _ => value)
  refine ⟨hK,fun e he => ⟨((hg ()).2 e he).1,?_⟩⟩
  have h' : e ≤ ((⌊e⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one e).le
  let a := s.input he.le (Nat.succ_pos _) h'
  obtain ⟨_,_,_,hR⟩ := SeparatedFields.polynomial (F:=fun _ : ℕ => s.pieces) R hc l hl
  intro j
  obtain ⟨V,hV,_⟩ := hR j e he.le a
  have eq : cutAt s e (U j) = s.P e * V := by
    ext v
    rw [read_band s he,value,ContinuousLinearMap.mul_apply,
      T.inner_identify (R j) _ (avg j) l a V hV v]
    rfl
  rw [eq]
  exact h (R j) e he.le a V hV (s.P e) (s.cut.contract e he.le)

theorem Compose.inward_order (loc : F.Local g pos t)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (ℓ : Fin 4 → Λ) :
    ∃ d : ℕ, ∀ k : ℕ, ∃ K : ℝ, ∀ (i : Fin 8) (r : ℝ), rayFloor k ≤ r →
      wholeBounds s (fun j => orderedWord g pos F (ℓ (siteTag i false)) (ℓ (siteTag i true))
        w r (k+j)) K d := by
  obtain ⟨d,h⟩ := word_order s (siteOrder F ℓ)
    ((Chart.cost_nonneg _).trans (site_cost F ℓ 0)) [false,true] (by decide)
  refine ⟨d,fun k => ?_⟩
  obtain ⟨K,hK⟩ := h (smallTime outerTime k)
  refine ⟨K,fun i r hr => ?_⟩
  let a : InwardSpread k := (i,⟨r,hr⟩)
  refine hK (inwardFamily g pos F loc ℓ hw hu k a) (fun _ => smallTime innerTime k)
    (inwardAverage g pos F loc ℓ hw hu k a) (inward_average g pos F loc ℓ hw hu k a) _ ?_
  intro j
  simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,small_shift]
  rfl

#print axioms XuGap.Compose.word_order
#print axioms XuGap.Compose.inward_order
end XuGap
