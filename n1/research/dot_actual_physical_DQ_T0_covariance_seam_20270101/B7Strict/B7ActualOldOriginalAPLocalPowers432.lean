import B7ActualOldOriginalAPLocalWilson432

/-! Literal nearest-neighbor support and exact original Wilson power row
agreement through any finite depth with no actual seam in the path cone. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem Near.symm {x y:Site n}(h:Near x y):Near y x:=by
  rcases h with h|⟨μ,h|h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨μ,Or.inr h⟩
  · exact Or.inr ⟨μ,Or.inl h⟩

theorem noNear_site {i j:Slot n}(h:¬Near i.1 j.1):i.1≠j.1:=
  fun he=>h (Or.inl he)
theorem noNear_slot {i j:Slot n}(h:¬Near i.1 j.1):i≠j:=
  fun he=>noNear_site h (congrArg Prod.fst he)

theorem actual_offNear_shift (U:Config n)(μ:Fin 4)(i j:Slot n)(h:¬Near i.1 j.1):
    shift U μ i j=0 ∧ Magnetic.shift U μ i j=0:=by
  have hh:j.1≠advance i.1 μ:=fun he=>h (Or.inr ⟨μ,Or.inl he⟩)
  simp [shift,Magnetic.shift,hh]

theorem actual_offNear_starShift (U:Config n)(μ:Fin 4)(i j:Slot n)(h:¬Near i.1 j.1):
    star (shift U μ) i j=0 ∧ star (Magnetic.shift U μ) i j=0:=by
  have hh:¬Near j.1 i.1:=fun hn=>h hn.symm
  have hz:=actual_offNear_shift U μ j i hh
  simp [Matrix.star_apply,hz.1,hz.2]

theorem actual_offNear_diff (U:Config n)(μ:Fin 4)(i j:Slot n)(h:¬Near i.1 j.1):
    wilsonDiff U μ i j=0 ∧ Magnetic.wilsonDiff U μ i j=0:=by
  have h1:=actual_offNear_shift U μ i j h
  have h2:=actual_offNear_starShift U μ i j h
  simp [wilsonDiff,Magnetic.wilsonDiff,h1.1,h1.2,h2.1,h2.2]

theorem actual_offNear_lap (U:Config n)(μ:Fin 4)(i j:Slot n)(h:¬Near i.1 j.1):
    wilsonLap U μ i j=0 ∧ Magnetic.wilsonLap U μ i j=0:=by
  have h1:=actual_offNear_shift U μ i j h
  have h2:=actual_offNear_starShift U μ i j h
  simp [wilsonLap,Magnetic.wilsonLap,Matrix.one_apply,noNear_slot h,h1.1,h1.2,h2.1,h2.2]

theorem liftSpin_mul_rowZero (S:Matrix (Fin 4) (Fin 4) ℂ)(A:Op n)(i j:Slot n)
    (h:∀q:Slot n,q.1=i.1→A q j=0):
    (liftSpin (n:=n) S*A) i j=0:=by
  have he:=liftSpin_mul_rowCongr S A 0 i j (by intro q hq;simpa using h q hq)
  simpa using he

theorem actual_offNear_wilsonX (U:Config n)(i j:Slot n)(h:¬Near i.1 j.1):
    wilsonX U i j=0 ∧
      ((-1:Op n)+∑ μ:Fin 4, (Magnetic.wilsonLap U μ+
        liftSpin (n:=n) (gammaSpin μ)*Magnetic.wilsonDiff U μ)) i j=0:=by
  have hA (μ:Fin 4):(liftSpin (n:=n) (gammaSpin μ)*wilsonDiff U μ) i j=0:=by
    apply liftSpin_mul_rowZero
    intro q hq
    exact (actual_offNear_diff U μ q j (hq ▸ h)).1
  have hP (μ:Fin 4):(liftSpin (n:=n) (gammaSpin μ)*Magnetic.wilsonDiff U μ) i j=0:=by
    apply liftSpin_mul_rowZero
    intro q hq
    exact (actual_offNear_diff U μ q j (hq ▸ h)).2
  simp [wilsonX,Matrix.sum_apply,Matrix.add_apply,Matrix.one_apply,noNear_slot h,hA,hP,(actual_offNear_lap U _ i j h).1,
    (actual_offNear_lap U _ i j h).2]

theorem actual_offNear_wilsonH (U:Config n)(i j:Slot n)(h:¬Near i.1 j.1):
    wilsonH U i j=0 ∧ Magnetic.wilsonH U i j=0:=by
  unfold wilsonH Magnetic.wilsonH chir
  constructor
  · apply liftSpin_mul_rowZero
    intro q hq
    exact (actual_offNear_wilsonX U q j (hq ▸ h)).1
  · apply liftSpin_mul_rowZero
    intro q hq
    exact (actual_offNear_wilsonX U q j (hq ▸ h)).2

def SafeCone : ℕ→Site n→Prop
  | 0,_=>True
  | k+1,x=>SeamFree x ∧ ∀y:Site n,Near x y→SafeCone k y

theorem actual_AP_local_power (U:Config n)(k:ℕ)(i j:Slot n)(h:SafeCone k i.1):
    (wilsonH U^k) i j=(Magnetic.wilsonH U^k) i j:=by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hn:Near i.1 q.1
    · rw [actual_AP_wilsonH_interior U i q h.1,ih q (h.2 q.1 hn)]
    · rw [(actual_offNear_wilsonH U i q hn).1,(actual_offNear_wilsonH U i q hn).2,zero_mul,zero_mul]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_power
