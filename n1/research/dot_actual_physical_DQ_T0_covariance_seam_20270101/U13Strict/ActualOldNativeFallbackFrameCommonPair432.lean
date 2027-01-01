import ActualOldNativeRawProtectedFrameL1432

/-! Actual fallback frame comparison needs no fictitious
weak minimizing branch. For arbitrary two endpoint gauge
frames, exact pair transport triangle bounds their relative
endpoint state by two actual transported pair path chords.
Choose one actual root with average pair row no larger than
the full mean. Source-only. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualPredictorTrueMean851
open scoped BigOperators

theorem actualOldRelativeTwoFramePairChord432(a b g h W:SU2):
    chord ((a*g⁻¹)*(b*h⁻¹)⁻¹)≤
      chord (a*W*b⁻¹)+chord (g*W*h⁻¹):=by
  have he:(a*g⁻¹)*(b*h⁻¹)⁻¹=
      (a*W*b⁻¹)*((b*h⁻¹)*(g*W*h⁻¹)⁻¹*(b*h⁻¹)⁻¹):=by group
  rw [he]
  exact (nativeChordMul _ _).trans (by rw [XuGap.ActualRepairPathCompatibility851.chordConj,XuGap.ActualRepairPathCompatibility851.chordInv])

variable {I J:Type}[Fintype I][Nonempty I][Fintype J]
theorem actualOldFramePairAverageRoot432(h:I→SU2):
    ∃c:SU2,(∑i:I,chord (c⁻¹*h i))≤
      (Fintype.card I:ℝ)⁻¹*∑i:I,∑j:I,chord (h i*(h j)⁻¹):=by
  let p:ℝ:=Fintype.card I
  have hp:0<p:=by dsimp [p];exact_mod_cast Fintype.card_pos
  let B:=p⁻¹*∑i:I,∑j:I,chord (h i*(h j)⁻¹)
  obtain ⟨j,hj⟩:∃j:I,(∑i:I,chord (h i*(h j)⁻¹))≤B:=by
    by_contra! hh
    have hs:∑j:I,B<∑j:I,∑i:I,chord (h i*(h j)⁻¹):=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _=>hh j)
    rw [Finset.sum_comm] at hs
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
    unfold B at hs
    rw [show (Fintype.card I:ℝ)=p from rfl,←mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hs
    exact (lt_irrefl _ hs)
  refine ⟨h j,?_⟩
  refine (le_of_eq ?_).trans hj
  apply Finset.sum_congr rfl
  intro i _
  have he:(h j)⁻¹*h i=(h j)⁻¹*(h i*(h j)⁻¹)*((h j)⁻¹)⁻¹:=by group
  rw [he,XuGap.ActualRepairPathCompatibility851.chordConj]

theorem actualOldFallbackTwoFrameL1_432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (h g:I→SU2):
    ∃c:SU2,∑i:I,chord (c⁻¹*h i*(g i)⁻¹)≤
      (Fintype.card I:ℝ)⁻¹*
        (actualOldPairChordTotal432 (fun i j o=>h i*W i j o*(h j)⁻¹) w+
         actualOldPairChordTotal432 (fun i j o=>g i*W i j o*(g j)⁻¹) w):=by
  let H:=fun i:I=>h i*(g i)⁻¹
  obtain ⟨c,hc⟩:=actualOldFramePairAverageRoot432 H
  have hpair:∀i j:I,chord (H i*(H j)⁻¹)≤
       (∑o:J,w o*chord (h i*W i j o*(h j)⁻¹))+
       (∑o:J,w o*chord (g i*W i j o*(g j)⁻¹)):=by
    intro i j
    calc
      _=∑o:J,w o*chord (H i*(H j)⁻¹):=by rw [←Finset.sum_mul,hs,one_mul]
      _≤∑o:J,w o*(chord (h i*W i j o*(h j)⁻¹)+chord (g i*W i j o*(g j)⁻¹)):=
        Finset.sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left
          (actualOldRelativeTwoFramePairChord432 (h i) (h j) (g i) (g j) (W i j o)) (hw o))
      _=_:=by simp only [mul_add,Finset.sum_add_distrib]
  have hsum:∑i:I,∑j:I,chord (H i*(H j)⁻¹)≤
      actualOldPairChordTotal432 (fun i j o=>h i*W i j o*(h j)⁻¹) w+
      actualOldPairChordTotal432 (fun i j o=>g i*W i j o*(g j)⁻¹) w:=by
    unfold actualOldPairChordTotal432
    simp only [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>by simpa only [Finset.sum_add_distrib] using hpair i j))
  refine ⟨c,?_⟩
  have hh:=hc.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  simpa only [H,mul_assoc] using hh

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldFallbackTwoFrameL1_432
