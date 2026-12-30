import SelectedSector.WindowVectors
import SelectedSector.CornerLimit
import SelectedSector.GramLimit

/-! A finite superposition of translated compact words lives on the
original smooth core. At fixed bra take the ket mesh limit first.
The formal adjoint acts on that fixed bra, so strong convergence
in Hilbert norm suffices for both limits. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {m : ℕ} {e : ℝ}

variable [CompleteSpace H] {ι : Type} {F : ContinuumFields S.resolution ι}

def shiftedWord (w : List (ActualGroundAtom F)) (n : ℕ) (k : ℤ) :=
  w.map fun a => a.shift (jointVector (meshTime n k))

def smoothWord (w : List (ActualGroundAtom F)) := actualGroundAtomAct w F.vacuum

theorem smoothWord_read (w : List (ActualGroundAtom F)) :
    (smoothWord w : H) = value F w := by
  have hi : atom (F:=F) F = id := funext fun _ => rfl
  rw [value_act,hi,List.map_id]
  rfl

def TimeWeights.word (d : TimeWeights m e) (w : List (ActualGroundAtom F)) (n : ℕ) :
    S.resolution.smooth :=
  ∑ k ∈ (d.a n).support, d.a n k • smoothWord (shiftedWord w n k)

theorem TimeWeights.word_limit (d : TimeWeights m e) (w : List (ActualGroundAtom F))
    (t : Translates S F) (hv : S.cut 0 F.vacuum = F.vacuum) :
    Tendsto (fun n => (d.word w n:H)) atTop
      (𝓝 (((S.input e).includeBand (S.damp m (value F w))) : H)) := by
  apply (d.strong S (value F w)).congr'
  filter_upwards with n
  rw [TimeWeights.word,Submodule.coe_sum,TimeWeights.vector]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Submodule.coe_smul,smoothWord_read,value_translate F t hv]
    rfl

omit [CompleteSpace H] in
theorem damp_inner (S : JointSpectrum H) (m : ℕ) (x y : H) :
    ⟪S.damp m x,y⟫_ℂ = ⟪x,S.damp m y⟫_ℂ := by
  rw [JointSpectrum.damp,S.starLaw (dampSymbol_bounded _)]
  simp only [dampSymbol,Complex.star_def,Complex.conj_ofReal]
  rfl

theorem damped_entry (A : CoreField S.resolution.smooth) (m n : ℕ) (x y : H) :
    ⟪x,S.dampedCut m (A.corner physicalUnit) n y⟫_ℂ =
      ⟪((S.input (1+(n:ℝ))).includeBand (S.damp m x) : H),
       (A.act ((S.input (1+(n:ℝ))).includeBand (S.damp m y)) : H)⟫_ℂ := by
  rw [JointSpectrum.dampedCut,JointSpectrum.lower_eq,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,← damp_inner,CoreField.corner_value,
    show (1+(n:ℝ)) * (physicalUnit:ℝ) = 1+n from mul_one _]

theorem TimeWeights.entry {n : ℕ} (d : TimeWeights m (1+(n:ℝ)))
    (A : CoreField S.resolution.smooth) (x y : List (ActualGroundAtom F))
    (t : Translates S F) (hv : S.cut 0 F.vacuum = F.vacuum) :
    OrderedLimit atTop (fun _ => atTop) (fun i j =>
      ⟪(d.word x i:H),(A.act (d.word y j):H)⟫_ℂ)
      ⟪value F x,S.dampedCut m (A.corner physicalUnit) n (value F y)⟫_ℂ := by
  rw [damped_entry]
  let z := (S.input (1+(n:ℝ))).includeBand (S.damp m (value F y))
  refine ⟨fun i => ⟪(d.word x i:H),(A.act z:H)⟫_ℂ,
    Eventually.of_forall fun i => ?_,
    (d.word_limit x t hv).inner (𝕜:=ℂ) tendsto_const_nhds⟩
  have hf (u v : S.resolution.smooth) :
      ⟪(u:H),(A.act v:H)⟫_ℂ = ⟪(A.reverse.act u:H),(v:H)⟫_ℂ := (A.reverse.formal u v).symm
  dsimp only
  rw [hf _ z]
  apply ((tendsto_const_nhds (x:=((A.reverse.act (d.word x i)):H))).inner
    (𝕜:=ℂ) (d.word_limit y t hv)).congr'
  exact Eventually.of_forall fun j => A.reverse.formal _ _

#print axioms XuGap.SelectedSector.shiftedWord
#print axioms XuGap.SelectedSector.smoothWord
#print axioms XuGap.SelectedSector.smoothWord_read
#print axioms XuGap.SelectedSector.TimeWeights.word
#print axioms XuGap.SelectedSector.TimeWeights.word_limit
#print axioms XuGap.SelectedSector.damp_inner
#print axioms XuGap.SelectedSector.damped_entry
#print axioms XuGap.SelectedSector.TimeWeights.entry
end XuGap.SelectedSector
