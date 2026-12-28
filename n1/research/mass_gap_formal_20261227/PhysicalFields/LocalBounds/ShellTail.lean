import LocalBounds.ShellDecay

/-!
# A uniform energy order for the equal-time tail

Adapt the localized interchange and list telescope of the pinned
XuGap.HighFactor and XuGap.TimeTelescope. Instead of existential
polynomial degrees for each window, retain a constant times K⁻¹.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 5500
variable {D H P : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : P → EnergyPieces D H} {A B F : P → ℝ → Module.End ℂ D}

variable {ι : Type*} {m : ℕ} {C : ℝ} {b : ContDiffBump (0:ℝ)}
    (S : ∀ w, SeparatedFields ι (E w) m C b) (hc : 0 ≤ C)

variable [CompleteSpace H]

include hc in
theorem Compose.rising_shell (f g : TimeTest) (l r : List ι) (i : ι) (hi : i ∉ l) :
    shellDecay E (fun w => (S w).word f l * ((S w).field i).scaled timeRising *
      (S w).word g r) := by
  have left := SeparatedFields.word_window S hc f l
  have right := SeparatedFields.word_window S hc g r
  have high := TimeField.window (fun w => (S w).field i) hc b timeRising
  have killed : shellDecay E (fun w => ((S w).field i).scaled timeRising *
      (S w).word f l * (S w).word g r) := by
    apply killed_shell
    intro w n a K hk hn v
    exact TimeField.rising_left ((S w).spectral i) (zero_lt_one.trans_le hk) hn
      ((S w).word f l K ((S w).word g r K (a.includeBand v)))
  refine restore_shell ?_ ((left.mul high).mul right)
  refine same_shell (local_shell killed ((high.mul left).mul right)) ?_
  intro w n a K hk hn v
  change ‖(E w).read n ((((S w).localWord f l * ((S w).field i).localScale b timeRising *
      (S w).localWord g r) K) (a.includeBand v))‖ =
    ‖(E w).read n (((((S w).field i).localScale b timeRising * (S w).localWord f l *
      (S w).localWord g r) K) (a.includeBand v))‖
  rw [(S w).move_left timeRising f i l hi,smul_mul_assoc,Pi.smul_apply,
    LinearMap.smul_apply, map_smul,norm_smul,(S w).sign_norm,one_mul]

include hc in
theorem Compose.falling_shell (f g : TimeTest) (l r : List ι) (i : ι) (hi : i ∉ r) :
    shellDecay E (fun w => (S w).word f l * ((S w).field i).scaled timeFalling *
      (S w).word g r) := by
  have left := SeparatedFields.word_window S hc f l
  have right := SeparatedFields.word_window S hc g r
  have high := TimeField.window (fun w => (S w).field i) hc b timeFalling
  have killed : shellDecay E (fun w => (S w).word f l * (S w).word g r *
      ((S w).field i).scaled timeFalling) := by
    apply killed_shell
    intro w n a K hk hn v
    change (E w).read n (((S w).word f l * (S w).word g r) K
      (((S w).field i).smear (timeDilate timeFalling K) (a.includeBand v))) = 0
    rw [TimeField.falling_right ((S w).spectral i) (zero_lt_one.trans_le hk) hn a v,
      map_zero, map_zero]
  refine restore_shell ?_ ((left.mul high).mul right)
  refine same_shell (local_shell killed ((left.mul right).mul high)) ?_
  intro w n a K hk hn v
  change ‖(E w).read n ((((S w).localWord f l * ((S w).field i).localScale b timeFalling *
      (S w).localWord g r) K) (a.includeBand v))‖ =
    ‖(E w).read n ((((S w).localWord f l * (S w).localWord g r *
      ((S w).field i).localScale b timeFalling) K) (a.includeBand v))‖
  rw [mul_assoc,(S w).move_right timeFalling g i r hi,mul_smul_comm,← mul_assoc,Pi.smul_apply,
    LinearMap.smul_apply, map_smul,norm_smul,(S w).sign_norm,one_mul]

include hc in
theorem Compose.splice_shell (l r : List ι) (hn : (l++r).Nodup) :
    shellDecay E (fun w => (S w).word (timeDilate timeLow 2) (l++r) -
      (S w).word (timeDilate timeLow 2) l * (S w).word timeLow r) := by
  let f := timeDilate timeLow 2
  induction r generalizing l with
  | nil =>
    simp only [List.append_nil,show ∀ w, (S w).word timeLow [] = 1 from fun _ => rfl,
      mul_one,sub_self]
    exact rapid_shell (rapid_zero E)
  | cons i r ih =>
    have hi : i ∉ l := fun h => List.disjoint_of_nodup_append hn h (by simp)
    have hr : i ∉ r := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
    have h := ih (l++[i]) (by simpa using hn)
    have a := Compose.rising_shell S hc f timeLow l r i hi
    have c := Compose.falling_shell S hc f timeLow l r i hr
    have e := add_shell h (add_shell a c)
    refine Eq.mp (congrArg (shellDecay E) ?_) e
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
theorem Compose.decay_shell (l : List ι) (hn : l.Nodup) :
    shellDecay E (fun w K => (S w).word timeLow l (2*K) - (S w).word timeLow l K) := by
  have h := Compose.splice_shell S hc [] l (by simpa using hn)
  refine Eq.mp (congrArg (shellDecay E) ?_) h
  funext w K
  rw [List.nil_append, show (S w).word (timeDilate timeLow 2) [] = 1 by rfl, one_mul,
    Pi.sub_apply,SeparatedFields.word_twice]

#print axioms XuGap.Compose.rising_shell
#print axioms XuGap.Compose.falling_shell
#print axioms XuGap.Compose.splice_shell
#print axioms XuGap.Compose.decay_shell
end XuGap
