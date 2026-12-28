import XuGap.GaugePairWord
import XuGap.PhysicalPairLaw

/-!
# Strict local criterion with both adjoint colour sums

Each term refers to a point at each of the two specified sites.
There is no averaging over link configurations in the criterion.
-/

noncomputable section
open Matrix Module
namespace XuGap

theorem positiveSummand {I : Type*} [Fintype I] {f : I → ℝ} (h : 0 < ∑ i, f i) :
    ∃ i, 0 < f i := by
  by_contra! hn
  exact (not_le.mpr h) (Finset.sum_nonpos fun i _ => hn i)

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)} {x y : BoxSite n}

def sitePairPf (D : CBlock (FullSlot n)) (x y : BoxSite n) : ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, centeredPairPf D (plusLabel x a) (plusLabel y b)

def readsPair (D : CBlock (FullSlot n)) (x y : BoxSite n) : Prop :=
  ∃ a b : Fin 3, ∀ v, D *ᵥ v = 0 →
    (∀ k, v (markedPairSlots (plusLabel x a) (plusLabel y b) k) = 0) → v = 0

omit [NeZero n] in
theorem validPlusPair_of_ne (h : x ≠ y) (a b : Fin 3) :
    validPlusPair (plusLabel x a) (plusLabel y b) :=
  ⟨fun he => h (congrArg (fun p : MajoranaPairs n => p.1.1) he),rfl,rfl⟩

theorem sitePair_continuous (x y : BoxSite n) :
    Continuous (fun D : CBlock (FullSlot n) => sitePairPf D x y) :=
  continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ => pairPf_continuous _ _

theorem chargedOverlap.sitePair_real (h : chargedOverlap D) (x y : BoxSite n) :
    ((sitePairPf D x y).re : ℂ) = sitePairPf D x y := by
  simp only [sitePairPf, Complex.re_sum, Complex.ofReal_sum, h.centered_real]

theorem chargedOverlap.sitePair_nonneg (h : chargedOverlap D) (hn : Even n) (hxy : x ≠ y) :
    0 ≤ (sitePairPf D x y).re := by
  simp only [sitePairPf, Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    h.centered_nonneg hn (validPlusPair_of_ne hxy a b)

theorem chargedOverlap.sitePair_iff (h : chargedOverlap D) (hn : Even n) (hxy : x ≠ y) :
    0 < (sitePairPf D x y).re ↔
    finrank ℂ (LinearMap.ker D.mulVecLin) = 4 ∧ readsPair D x y := by
  simp only [sitePairPf, Complex.re_sum]
  constructor
  · intro hpos
    obtain ⟨a,ha⟩ := positiveSummand hpos
    obtain ⟨b,hb⟩ := positiveSummand ha
    obtain ⟨hk,hr⟩ := (h.saturation_iff hn (validPlusPair_of_ne hxy a b)).mp hb
    exact ⟨hk,a,b,hr⟩
  · rintro ⟨hk,a,b,hr⟩
    have h₀ (c d : Fin 3) := h.centered_nonneg hn (validPlusPair_of_ne hxy c d)
    have hp := (h.saturation_iff hn (validPlusPair_of_ne hxy a b)).mpr ⟨hk,hr⟩
    exact (hp.trans_le (Finset.single_le_sum (f := fun d : Fin 3 =>
      (centeredPairPf D (plusLabel x a) (plusLabel y d)).re)
      (fun d _ => h₀ a d) (Finset.mem_univ b))).trans_le
      (Finset.single_le_sum (fun c _ => Finset.sum_nonneg (fun d _ => h₀ c d))
        (Finset.mem_univ a))

theorem chargedOverlap.sitePair_pure (h : chargedOverlap D) (hn : Even n) (hxy : x ≠ y)
    (hz : 0 < (sitePairPf D x y).re) :
    ∀ v, D *ᵥ v = 0 → spinGrade n *ᵥ v = v := by
  simp only [sitePairPf, Complex.re_sum] at hz
  obtain ⟨a,ha⟩ := positiveSummand hz
  obtain ⟨b,hb⟩ := positiveSummand ha
  apply (h.pair_four hn (validPlusPair_of_ne hxy a b) ?_).2.1
  intro he
  rw [he, Complex.zero_re] at hb
  exact lt_irrefl _ hb

theorem chargedOverlap.sitePair_regular (h : chargedOverlap D) (hn : Even n) (hxy : x ≠ y)
    (hd : D.det ≠ 0) : sitePairPf D x y = 0 := by
  unfold sitePairPf
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    h.centered_regular hn (validPlusPair_of_ne hxy a b) hd

end XuGap

#print axioms XuGap.positiveSummand
#print axioms XuGap.validPlusPair_of_ne
#print axioms XuGap.sitePair_continuous
#print axioms XuGap.chargedOverlap.sitePair_real
#print axioms XuGap.chargedOverlap.sitePair_nonneg
#print axioms XuGap.chargedOverlap.sitePair_iff
#print axioms XuGap.chargedOverlap.sitePair_pure
#print axioms XuGap.chargedOverlap.sitePair_regular
