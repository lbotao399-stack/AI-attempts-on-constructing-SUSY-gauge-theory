import XuGap.HighFactor

/-!
# Dyadic differences for the whole word

The prefix at twice the scale and the suffix at the original
scale retain their order. Only one annular factor is split.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

theorem timeDilate_linear (f g : TimeTest) (K : ℝ) :
    timeDilate (f-g) K = timeDilate f K - timeDilate g K := by
  by_cases hk : K = 0
  · simp [timeDilate,hk]
  simp [timeDilate,hk,map_sub,smul_sub]

theorem timeDilate_linear_add (f g : TimeTest) (K : ℝ) :
    timeDilate (f+g) K = timeDilate f K + timeDilate g K := by
  by_cases hk : K = 0
  · simp [timeDilate,hk]
  simp [timeDilate,hk,map_add,smul_add]

variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

variable {ι : Type*} {m : ℕ} {C : ℝ} {b : ContDiffBump (0 : ℝ)}
    (S : ∀ w, SeparatedFields ι (E w) m C b) (hc : 0 ≤ C)

theorem TimeField.difference {F : EnergyPieces D H} (T : TimeField F m C) :
    T.scaled (timeDilate timeLow 2) - T.scaled timeLow =
      T.scaled timeRising + T.scaled timeFalling := by
  funext K
  simp only [Pi.sub_apply,Pi.add_apply,TimeField.scaled, ← map_sub, ← map_add,
    ← timeDilate_linear, ← timeDilate_linear_add]
  rw [timeFalling,add_sub_cancel]

theorem SeparatedFields.word_twice {F : EnergyPieces D H}
    (T : SeparatedFields ι F m C b) (l : List ι) (K : ℝ) :
    T.word (timeDilate timeLow 2) l K = T.word timeLow l (2*K) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [T.word_cons,T.word_cons,Pi.mul_apply,Pi.mul_apply,TimeField.scaled_twice,ih]

variable [CompleteSpace H]

include hc in
theorem SeparatedFields.partial_shell (l r : List ι) (hn : (l++r).Nodup) :
    BandDecay E (fun w => (S w).word (timeDilate timeLow 2) (l++r) -
      (S w).word (timeDilate timeLow 2) l * (S w).word timeLow r) := by
  let f := timeDilate timeLow 2
  induction r generalizing l with
  | nil =>
    simp only [List.append_nil,show ∀ w, (S w).word timeLow [] = 1 from fun _ => rfl,
      mul_one,sub_self]
    exact band_decay_zero E
  | cons i r ih =>
    have hi : i ∉ l := fun h => List.disjoint_of_nodup_append hn h (by simp)
    have hr : i ∉ r := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    have h := ih (l++[i]) (by simpa using hn)
    have a := SeparatedFields.rising S hc f timeLow l r i hi
    have c := SeparatedFields.falling S hc f timeLow l r i hr
    have e := h.add (a.add c)
    refine Eq.mp (congrArg (BandDecay E) ?_) e
    funext w
    rw [Pi.add_apply,Pi.add_apply,List.append_assoc,List.singleton_append,
      (S w).word_append _ l [i], (S w).word_cons _ i r]
    have h1 : (S w).word f [i] = ((S w).field i).scaled f := by
      simp [SeparatedFields.word]
    change _ - ((S w).word f l * (S w).word f [i]) * _ + _ = _
    rw [h1, ← add_mul, ← mul_add, ← TimeField.difference, mul_sub,sub_mul,mul_assoc
      ((S w).word f l) (((S w).field i).scaled timeLow)]
    exact sub_add_sub_cancel _ _ _

include hc in
theorem SeparatedFields.shell (l : List ι) (hn : l.Nodup) :
    BandDecay E (fun w K => (S w).word timeLow l (2*K) - (S w).word timeLow l K) := by
  have h := SeparatedFields.partial_shell S hc [] l (by simpa using hn)
  refine Eq.mp (congrArg (BandDecay E) ?_) h
  funext w K
  rw [List.nil_append, show (S w).word (timeDilate timeLow 2) [] = 1 by rfl, one_mul,
    Pi.sub_apply,SeparatedFields.word_twice]

end XuGap
