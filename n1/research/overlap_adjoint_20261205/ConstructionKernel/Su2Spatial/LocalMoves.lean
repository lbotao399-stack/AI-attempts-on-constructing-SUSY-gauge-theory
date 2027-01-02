import Su2Spatial.Algebra

/-! The spin multiplier and the order reversal act before taking the
limit. All time translates have the same spatial support. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}

theorem boundedBorel.move (hc : boundedBorel c) (y : CoverSite) :
    boundedBorel (fun r => c r ∘ (Torus.translate y).cfg) := by
  intro r
  obtain ⟨hm,M,hM⟩ := hc r
  exact ⟨hm.comp (Move.continuous_cfg _).measurable,M,fun _ => hM _⟩

theorem boundedBorel.reflect (hc : boundedBorel c) :
    boundedBorel (fun r U => star (c r (reflectedLinks U))) := by
  intro r
  obtain ⟨hm,M,hM⟩ := hc r
  have hf : Continuous (reflectedLinks (n:=r.geometry.n)) :=
    (rcfg_continuous _).comp (Move.continuous_cfg _)
  refine ⟨continuous_star.measurable.comp (hm.comp hf.measurable),M,?_⟩
  intro U
  rw [norm_star]
  exact hM _

theorem localTest.translate {y : CoverSite} (h : localTest b P) (hy : inCube d y) :
    localTest (b+d) (fun r => moveSource r (Torus.translate y) (P r)) := by
  induction h with
  | zero =>
    convert localTest.zero (b:=b+d) using 1
    funext r U
    simp [moveSource]
  | add _ _ hu hv =>
    convert hu.add hv using 1
    funext r U
    simp only [moveSource,Pi.add_apply,map_add]
  | word c v hc hb hv =>
    convert localTest.word _ (fun j => ((v j).1+y,(v j).2)) (hc.translate hy)
      (hb.move y) (fun j => (hv j).add hy) using 1
    funext r
    simp only [localWord,source_move_word,box_translate]
    rfl

theorem localTest.time (h : localTest b P) (t : ℤ) :
    localTest b (fun r => timeShift r t (P r)) := h.translate (time_inCube t)

theorem blade_scale {n : Shape} (a : Fin k → ℂ) (f : Fin k → Test (Slot n)) :
    blade (fun i => a i • f i) = (∏ i, a i) • blade f :=
  (ExteriorAlgebra.ιMulti ℂ (M:=Test (Slot n)) k).toMultilinearMap.map_smul_univ a f

theorem localTest.reflection (h : localTest b P) :
    localTest b (fun r => reflected r (P r)) := by
  induction h with
  | zero =>
    convert localTest.zero (b:=b) using 1
    funext r
    simpa using reflected_smul r 0 (1 : SourcePolynomial r)
  | add _ _ hf hg =>
    simp only [Pi.add_apply,reflected_add]
    exact hf.add hg
  | @word k c v hc hb hv =>
    let x : Fin k → CoverSlot := fun i => (reverseTime (v i.rev).1 + coverStep 3,
      (v i.rev).2.1.rev,(v i.rev).2.2)
    let a := fun i : Fin k =>
      if (v i.rev).2.1 = 0 ∨ (v i.rev).2.1 = 3 then (-1:ℂ) else 1
    have hx : ∀ i, inCube b (x i).1 := fun i => (hv i.rev).reverse.add timeStep_inCube
    convert (localTest.word _ x hc.reflected hb.reflect hx).smul (∏ i, a i) using 1
    funext r U
    simp only [localWord,source_reflected_word,Pi.smul_apply,insertion,box_reflected,
      blade_scale,smul_smul,x,a]
    rw [mul_comm]

theorem localTest.times (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, localTest b (F i)) :
    localTest b (fun r => timeWord r (fun j => F j r) t) := by
  induction k with
  | zero => simp only [timeWord,List.ofFn_zero,List.prod_nil]; exact localTest.unit
  | succ k ih =>
    have g := ih (fun j => F j.succ) (fun j => t j.succ) (fun j => hf j.succ)
    simp only [timeWord,List.ofFn_succ,List.prod_cons]
    exact ((hf 0).time (t 0)).mul g

end Thermal.Su2Construction
end
