import LocalBounds.WordBounds

/-!
# Bounds with the sector among the varying parameters

The point-splitting argument is run only once, before specializing
the dyadic scale. The common input domain D is retained.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H

theorem Compose.varying_words {n : ℕ} {ι K : Type*} (σ : K → Sector D) {C : ℝ} {b : ContDiffBump (0:ℝ)}
    (G : ∀ k, SeparatedFields ι (σ k).pieces n C b) (hc : 0 ≤ C)
    (l : List ι) (hl : l.Nodup) (c : ι → ContDiffBump (0:ℝ))
    (R : ∀ k, ℕ → SeparatedFields ι (σ k).pieces n C b)
    (avg : ∀ k j i, TimeAverageOf ((R k j).field i) ((G k).field i)
      (timeDilate (timeBump (c i)) (2^j)))
    (U : K → ℕ → Ops D)
    (value : ∀ k j, (U k j).act = (G k).smoothWord
      (fun i => timeDilate (timeBump (c i)) (2^j)) l) :
    ∃ (d : ℕ) (M : ℝ), ∀ k, wholeBounds (σ k) (U k) M d := by
  obtain ⟨d,M,hM,h⟩ := uniform_products (E := fun k : K => (σ k).pieces) G hc l hl c R avg
  refine ⟨d,M,fun k => ⟨hM,?_⟩⟩
  let s := σ k
  intro e he
  have h' : e ≤ ((⌊e⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one e).le
  obtain ⟨⟨V,_,ht⟩,hb⟩ := h k e he.le (s.input he.le (Nat.succ_pos _) h')
    (s.P e) (s.cut.contract e he.le) (fun j => cutAt s e (U k j))
    (fun j u => by rw [read_band s he,value];rfl)
  exact ⟨ht.cauchySeq,hb⟩

theorem Compose.whole_offset {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
    (h : wholeBounds s W M n) (k : ℕ) : wholeBounds s (fun j => W (j+k)) M n := by
  refine ⟨h.1,fun e he => ⟨?_,fun j => (h.2 e he).2 (j+k)⟩⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete (h.2 e he).1
  exact (hL.comp (tendsto_add_atTop_nat k)).cauchySeq

#print axioms XuGap.Compose.varying_words
#print axioms XuGap.Compose.whole_offset
end XuGap
