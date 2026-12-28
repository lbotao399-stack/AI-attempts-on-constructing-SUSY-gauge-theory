import XuGap.RemoteWords
import XuGap.CenteredReading

/-!
# Removing the constant for an even centered point field by graded locality
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff ENat
namespace XuGap

variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  {R : UnitResolution H} (X : ContinuumSector S L ι)

variable (i : ι) (hi : X.fields.parity i = false)
    (hz : (X.fields.form i).read 0 X.fields.vacuum X.fields.vacuum = 0)

theorem ContinuumSector.core_vacuum (x : Momentum) :
    S.translate x X.fields.vacuum = X.fields.vacuum :=
  Subtype.ext (X.move_vac x)

include hz in
theorem ContinuumSector.vacuum_zero (x : Momentum) :
    (X.fields.form i).read x X.fields.vacuum X.fields.vacuum = 0 := by
  have h := X.translate i 0 x X.fields.vacuum X.fields.vacuum
  rwa [zero_add,X.core_vacuum,hz] at h

def ContinuumSector.pointCenter (hi : X.fields.parity i = false)
    (hz : (X.fields.form i).read 0 X.fields.vacuum X.fields.vacuum = 0) :
    CenteredLocal X.translations (X.fields.form i) where
  embed := S.resolution.smooth.subtype
  vac := X.fields.vacuum
  omega := rfl
  words := X.fields.remoteKets i
  dense v := by
    obtain ⟨a,ha⟩ := X.cyclic v ((X.fields.form i).m+2)
    choose W hw he using fun j => X.fields.remote_generated i hi (a j)
    exact ⟨W,hw,by simpa only [he] using ha⟩
  adjoint := by
    rintro W ⟨e,_,a⟩ u v
    rw [e]
    simpa only [inner_conj_symm] using
      congrArg (starRingEnd ℂ) (a v u)
  compact g τ ht := by
    obtain ⟨f,hf,h⟩ := g.physical_smear ht
    choose b hb hs ha using fun x => translated_test x f hf
    have read (x : Momentum) (u v : S.resolution.smooth) :
        ⟪(u : H),((X.fields.smear i (b x)).act v : H)⟫_ℂ =
        spaceSmear g.f (fun y => (X.fields.form i).read y u v) τ x := by
      rw [X.fields.sample i _ (hb x),← h,← integral_add_right_eq_self
        (fun y => b x y * (X.fields.form i).read y u v) x]
      apply integral_congr_ae
      filter_upwards with y
      rw [ha,add_comm y x]
    refine ⟨fun x => (X.fields.smear i (b x)).act,read,?_,?_,?_⟩
    · change ⟪(X.fields.vacuum : H),((X.fields.smear i (b 0)).act X.fields.vacuum : H)⟫_ℂ = 0
      rw [read,spaceSmear]
      simp only [X.vacuum_zero i hz,mul_zero,integral_zero]
    · have c (x : Momentum) := X.smear_shift x i f (b x) hf (hb x) (ha x) X.fields.vacuum
      intro x
      have e : (X.fields.smear i (b 0)).act X.fields.vacuum =
          (X.fields.smear i f).act X.fields.vacuum := by
        have t := c 0
        rw [X.core_vacuum] at t
        refine t.trans (Subtype.ext ?_)
        change S.move 0 _ = _
        rw [S.move_zero,ContinuousLinearMap.one_apply]
      rw [e]
      have t := c x
      rw [X.core_vacuum] at t
      exact congrArg S.resolution.smooth.subtype t
    · rintro W ⟨e,hW,_⟩ x
      rw [e]
      filter_upwards [hW x _ hf] with j hj
      exact (hj _ (hb _) (hs _)).eq

#print axioms XuGap.ContinuumSector.core_vacuum
#print axioms XuGap.ContinuumSector.vacuum_zero

end XuGap
