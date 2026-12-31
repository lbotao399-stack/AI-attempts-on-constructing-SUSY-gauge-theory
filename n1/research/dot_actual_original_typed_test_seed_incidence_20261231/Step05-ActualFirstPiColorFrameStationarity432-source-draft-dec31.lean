import Step05ActualFirstPiColorFrameObjective432
import ActualFrameFlatProjectedY432

/-! The actual projected frame equation commutes with the existing
physical pi-color sign. Use directional derivative uniqueness on
the *same* actual objective; protected differentiability is retained. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualFirstPiColorFrameP432 (a:Fin 3)(z:FrameVec I):
    frameP *ᵥ actualFirstPiColorFrameVec432 a z=
      actualFirstPiColorFrameVec432 a (frameP *ᵥ z):=by
  funext p
  rw [actualFrameMeanProjectionRead432]
  unfold actualFirstPiColorFrameVec432
  rw [actualFrameMeanProjectionRead432,←Finset.mul_sum]
  ring

theorem actualFirstPiColorFrameGradient432
    (a:Fin 3)(U:Config n)(W:ActualFramePairRoutes n I J)
    (v:ActualFrameInput n)(z:FrameVec I)
    (hp:∀p:FrameSlot I, HasDerivAt
      (fun t:ℝ=>actualFrameObjective U W v (z+t • Pi.single p 1))
      (actualFrameGradient U W v z p) 0)
    (hq:∀p:FrameSlot I, HasDerivAt
      (fun t:ℝ=>actualFrameObjective (actualFirstPiColorField432 a U) W
        (actualFirstPiColorInput432 a v)
        (actualFirstPiColorFrameVec432 a z+t • Pi.single p 1))
      (actualFrameGradient (actualFirstPiColorField432 a U) W
        (actualFirstPiColorInput432 a v)
        (actualFirstPiColorFrameVec432 a z) p) 0):
    actualFrameGradient (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v) (actualFirstPiColorFrameVec432 a z)=
      actualFirstPiColorFrameVec432 a (actualFrameGradient U W v z):=by
  funext p
  let e:ℝ:=actualFirstPiColorSign432 a p.2
  have he:e=1 ∨ e=(-1):=by
    unfold e actualFirstPiColorSign432
    split <;> simp
  have hline:∀t:ℝ,
      actualFirstPiColorFrameVec432 a (z+t • Pi.single p 1)=
      actualFirstPiColorFrameVec432 a z+(e*t) • Pi.single p 1:=by
    intro t
    funext q
    by_cases hq':q=p
    · subst q
      simp [actualFirstPiColorFrameVec432,e]
      ring
    · simp [actualFirstPiColorFrameVec432,Pi.single_eq_of_ne hq']
  let F:=fun t:ℝ=>actualFrameObjective U W v (z+t • Pi.single p 1)
  let G:=fun t:ℝ=>actualFrameObjective (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v)
      (actualFirstPiColorFrameVec432 a z+t • Pi.single p 1)
  have hFG:∀t:ℝ,G (e*t)=F t:=by
    intro t
    dsimp [F,G]
    rw [←hline t,actualFirstPiColorObjective432]
  have hs:HasDerivAt (fun t:ℝ=>e*t) e 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul e
  have hd:HasDerivAt F
      (actualFrameGradient (actualFirstPiColorField432 a U) W
        (actualFirstPiColorInput432 a v)
        (actualFirstPiColorFrameVec432 a z) p*e) 0:=by
    have hg' : HasDerivAt G _ (e*0) := by simpa [G] using hq p
    rw [show F=(fun t:ℝ=>G (e*t)) from (funext hFG).symm]
    exact hg'.comp 0 hs
  have h:=hd.unique (hp p)
  change actualFrameGradient (actualFirstPiColorField432 a U) W
    (actualFirstPiColorInput432 a v)
    (actualFirstPiColorFrameVec432 a z) p=e*actualFrameGradient U W v z p
  rcases he with h1|h1 <;> rw [h1] at h ⊢ <;> linarith

theorem actualFirstPiColorFrameY432
    (a:Fin 3)(U:Config n)(W:ActualFramePairRoutes n I J)
    (v:ActualFrameInput n)(z:FrameVec I)
    (hgrad:actualFrameGradient (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v)
      (actualFirstPiColorFrameVec432 a (frameP *ᵥ z))=
      actualFirstPiColorFrameVec432 a (actualFrameGradient U W v (frameP *ᵥ z))):
    actualFrameY (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v) (actualFirstPiColorFrameVec432 a z)=
      actualFirstPiColorFrameVec432 a (actualFrameY U W v z):=by
  unfold actualFrameY
  rw [actualFirstPiColorFrameP432,hgrad,actualFirstPiColorFrameP432]
  simp only [Matrix.sub_mulVec,Matrix.one_mulVec,actualFirstPiColorFrameP432]
  funext p
  simp [actualFirstPiColorFrameVec432]
  ring

theorem actualFirstPiColorFrameRoot432
    (a:Fin 3)(U:Config n)(W:ActualFramePairRoutes n I J)
    (v:ActualFrameInput n)(z:FrameVec I)
    (hy:actualFrameY (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v) (actualFirstPiColorFrameVec432 a z)=
      actualFirstPiColorFrameVec432 a (actualFrameY U W v z))
    (hz:actualFrameY U W v z=0):
    actualFrameY (actualFirstPiColorField432 a U) W
      (actualFirstPiColorInput432 a v) (actualFirstPiColorFrameVec432 a z)=0:=by
  rw [hy,hz]
  funext p
  simp [actualFirstPiColorFrameVec432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPiColorFrameRoot432
