import MeanCorrection

/-! True complex multilinearity of the connected correction on the actual
tagged physical product coefficients of a canonical hierarchy. Finiteness
of the positional log and integral linearity preserve each fixed label. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Topology SchwartzMap BigOperators
open MeasureTheory Set
open Step18.Canonical Step17Prep.Product Step17Prep.Subset Step17Prep.Exponent
open Step17Prep.Log Step17Prep.Jet Step17Prep.TranslationAverage
open Step17Prep.JointDensity Step17Prep.JointRealization Step17Prep.JointUniform
namespace Step17Prep.CorrectedUniform

theorem sub_profileLinear {F G : Coeff Letter} (hF : ProfileLinear F) (hG : ProfileLinear G) :
    ProfileLinear (F-G) := by
  constructor
  · intro pre post a f g
    simp only [Pi.sub_apply,hF.add,hG.add]
    ring
  · intro pre post a c f
    simp only [Pi.sub_apply,hF.smul,hG.smul]
    ring

theorem log_profileLinear {Z : Coeff Letter} (hZ : ProfileLinear Z) :
    ProfileLinear (actualLog grade Z) := by
  have hA : ProfileLinear (aug Z) := sub_profileLinear hZ one_profileLinear
  constructor
  · intro pre post a f g
    simp only [actualLog,truncLog_apply,List.length_append,List.length_cons]
    simp_rw [(power_profileLinear hA _).add pre post a f g]
    simp only [mul_add,Finset.sum_add_distrib]
  · intro pre post a c f
    simp only [actualLog,truncLog_apply,List.length_append,List.length_cons]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [(power_profileLinear hA (n+1)).smul pre post a c f]
    ring

theorem translated_profileLinear {F : Coeff Letter} (hF : ProfileLinear F)
    (x : Coordinates) : ProfileLinear (translatedCoeff F x) := by
  let v : Paper.Space := WithLp.toLp 2 x
  let T : JointTest 1→L[ℂ] JointTest 1 := SchwartzMap.compSubConstCLM ℂ (fun _=>v)
  constructor
  · intro pre post a f g
    simp only [translatedCoeff,pullback,List.map_append,List.map_cons]
    change F (pre.map (translateLetter v)++⟨a,T (f+g)⟩::post.map (translateLetter v))=_
    rw [map_add,hF.add]
    rfl
  · intro pre post a c f
    simp only [translatedCoeff,pullback,List.map_append,List.map_cons]
    change F (pre.map (translateLetter v)++⟨a,T (c•f)⟩::post.map (translateLetter v))=_
    rw [map_smul,hF.smul]
    rfl

def meanLog (a0 : ℝ) (S : Hierarchy) : Coeff Letter := fun w=>
  cellAverage a0 (fun x=>translatedCoeff (actualLog grade (wordEval S)) x w)

theorem meanLog_profileLinear (a0 : ℝ) (S : Hierarchy) :
    ProfileLinear (meanLog a0 S) := by
  have hK := log_profileLinear (wordEval_profileLinear S)
  constructor
  · intro pre post a f g
    unfold meanLog
    have he : (fun x=>translatedCoeff (actualLog grade (wordEval S)) x
        (pre++⟨a,f+g⟩::post)) =
      (fun x=>translatedCoeff (actualLog grade (wordEval S)) x (pre++⟨a,f⟩::post)+
        translatedCoeff (actualLog grade (wordEval S)) x (pre++⟨a,g⟩::post)) :=
      funext fun x=>(translated_profileLinear hK x).add pre post a f g
    rw [he]
    unfold cellAverage
    rw [integral_add (oldHierarchy_log_integrable S a0 _) (oldHierarchy_log_integrable S a0 _)]
    ring
  · intro pre post a c f
    unfold meanLog
    have he : (fun x=>translatedCoeff (actualLog grade (wordEval S)) x (pre++⟨a,c•f⟩::post)) =
        (fun x=>c*translatedCoeff (actualLog grade (wordEval S)) x (pre++⟨a,f⟩::post)) :=
      funext fun x=>(translated_profileLinear hK x).smul pre post a c f
    rw [he]
    unfold cellAverage
    rw [integral_const_mul]
    ring

theorem actualDelta_profileLinear (S : Hierarchy) (a0 : ℝ) :
    ProfileLinear (connectedCellDelta a0 (wordEval S)) :=
  sub_profileLinear (meanLog_profileLinear a0 S) (log_profileLinear (wordEval_profileLinear S))

theorem actualCorrected_profileLinear (S : Hierarchy) (a0 : ℝ) :
    ProfileLinear (actualCorrectedCoeff S a0) :=
  correction_profileLinear (actualDelta_profileLinear S a0) (wordEval_profileLinear S)

end Step17Prep.CorrectedUniform
