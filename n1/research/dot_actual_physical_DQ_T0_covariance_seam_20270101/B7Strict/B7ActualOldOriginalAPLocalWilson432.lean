import B7ActualOldOriginalRetainedPairCut432

/-! Exact locality of the literal original A/P WilsonH comparison on the
same physical link configuration away from actual thermal/magnetic seams.
No ideal law or uniform measure comparison assumed. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def Near (x y:Site n):Prop:= x=y ∨ ∃ μ:Fin 4,y=advance x μ ∨ x=advance y μ
def SeamFree (x:Site n):Prop:=
  ∀ μ:Fin 4, (coord x μ).val+1≠n ∧
    ∀y:Site n, advance y μ=x → (coord y μ).val+1≠n

theorem actual_AP_shift_interior (U:Config n)(μ:Fin 4)(i j:Slot n)
    (h:(coord i.1 μ).val+1≠n):
    shift U μ i j=Magnetic.shift U μ i j:=by
  simp [shift,Magnetic.shift,spinSeam,Magnetic.seamLink,h]

theorem actual_AP_starShift_interior (U:Config n)(μ:Fin 4)(i j:Slot n)
    (h:SeamFree i.1):star (shift U μ) i j=star (Magnetic.shift U μ) i j:=by
  simp only [Matrix.star_apply]
  by_cases hh:i.1=advance j.1 μ
  · rw [actual_AP_shift_interior U μ j i ((h μ).2 j.1 hh.symm)]
  · simp [shift,Magnetic.shift,hh]

theorem liftSpin_mul_rowCongr (S:Matrix (Fin 4) (Fin 4) ℂ)(A B:Op n)(i j:Slot n)
    (h:∀q:Slot n,q.1=i.1→A q j=B q j):
    (liftSpin (n:=n) S*A) i j=(liftSpin (n:=n) S*B) i j:=by
  simp only [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hh:q.1=i.1
  · rw [h q hh]
  · simp [liftSpin,Ne.symm hh]

theorem actual_AP_diff_interior (U:Config n)(μ:Fin 4)(i j:Slot n)
    (h:SeamFree i.1):
    wilsonDiff U μ i j=Magnetic.wilsonDiff U μ i j:=by
  simp [wilsonDiff,Magnetic.wilsonDiff,actual_AP_shift_interior U μ i j (h μ).1,
    actual_AP_starShift_interior U μ i j h]

theorem actual_AP_lap_interior (U:Config n)(μ:Fin 4)(i j:Slot n)
    (h:SeamFree i.1):
    wilsonLap U μ i j=Magnetic.wilsonLap U μ i j:=by
  simp [wilsonLap,Magnetic.wilsonLap,actual_AP_shift_interior U μ i j (h μ).1,
    actual_AP_starShift_interior U μ i j h]

theorem actual_AP_wilsonX_interior (U:Config n)(i j:Slot n)
    (h:SeamFree i.1):
    wilsonX U i j=((-1:Op n)+∑ μ:Fin 4, (Magnetic.wilsonLap U μ+
      liftSpin (n:=n) (gammaSpin μ)*Magnetic.wilsonDiff U μ)) i j:=by
  simp only [wilsonX,Matrix.add_apply,Matrix.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro μ hm
  rw [actual_AP_lap_interior U μ i j h]
  congr 1
  apply liftSpin_mul_rowCongr
  intro q hq
  exact actual_AP_diff_interior U μ q j (hq ▸ h)

theorem actual_AP_wilsonH_interior (U:Config n)(i j:Slot n)
    (h:SeamFree i.1):wilsonH U i j=Magnetic.wilsonH U i j:=by
  unfold wilsonH Magnetic.wilsonH chir
  apply liftSpin_mul_rowCongr
  intro q hq
  exact actual_AP_wilsonX_interior U q j (hq ▸ h)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_wilsonH_interior
