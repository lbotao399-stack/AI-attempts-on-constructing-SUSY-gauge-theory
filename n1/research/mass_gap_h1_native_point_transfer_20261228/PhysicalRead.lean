import D4Bridge.Rectangles
import D4Bridge.FifthTest
import D4Bridge.FiniteRead

/-!
# Identifying the integral with the original smeared field

Only compact tests are used to read the field. The two waves meeting
the untested block have opposite signs. After moving the left one
across the pairing the point form sees the same negative translation
in both arguments.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

omit [CompleteSpace H] in
private theorem input_move (S : JointSpectrum H) (b : ℝ) (z : Momentum) (u : H) :
    (S.input b).includeBand (S.move z u) =
      S.translate z ((S.input b).includeBand u) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (S.U_cut (splitPosition z) b).eq.symm u

theorem fifth_orbit (l m i : ℕ) (x : Momentum) (u v : H) :
    ⟪u,(wave S (e i*l) (e i)⁻¹ x * fifthArray S e (X.fields.form a) l m i *
      wave S (e i*m) (-(e i)⁻¹) x) v⟫_ℂ =
      (↑((e i)⁻¹ ^ 5) : ℂ) * (X.fields.form a).read ((e i)⁻¹ • x)
        ((S.input (e i*l)).includeBand u) ((S.input (e i*m)).includeBand v) := by
  let z := (e i)⁻¹ • x
  have swap (v : H) : ⟪u,S.move z v⟫_ℂ = ⟪S.move (-z) u,v⟫_ℂ := by
    rw [S.move_inner,neg_neg]
  rw [wave,wave,neg_smul]
  change ⟪u,S.move z (S.cut (e i*l)
    (fifthArray S e (X.fields.form a) l m i (S.move (-z) (S.cut (e i*m) v))))⟫_ℂ = _
  rw [swap,← (S.cut_band _).hermitian,fifth_element,S.include_twice le_rfl,
    input_move,input_move,S.include_twice le_rfl]
  have h := X.translate a z (-z) ((S.input (e i*l)).includeBand u)
    ((S.input (e i*m)).includeBand v)
  rw [add_neg_cancel] at h
  rw [h]

theorem physical_identifies (he : ∀ i, 0 < e i) {η : ℝ} {f : SpaceTest}
    (hf : LocalTest η f) :
    Identifies S e (fifthArray S e (X.fields.form a)) f
      (fun i => (X.fields.smear a (fifthTest (he i) f)).act) := by
  intro l m i v
  apply ext_inner_left ℂ
  intro u
  change ⟪u,S.cut (e i*l) ((X.fields.smear a (fifthTest (he i) f)).act
    ((S.input (e i*m)).includeBand v))⟫_ℂ = _
  rw [← (S.cut_band _).hermitian]
  change ⟪((S.input (e i*l)).includeBand u:H),_⟫_ℂ = _
  rw [X.fields.sample _ _ (compact_of_local (fifth_local (he i) hf)),fifth_integral]
  let g := fifthArray S e (X.fields.form a)
  let R : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  change _ = R (sample S e g f l m i)
  rw [sample,← R.integral_comp_comm (op_integrable S e g he f l m i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change _ = ⟪u,f x • ((wave S (e i*l) (e i)⁻¹ x *
    fifthArray S e (X.fields.form a) l m i * wave S (e i*m) (-(e i)⁻¹) x) v)⟫_ℂ
  rw [inner_smul_right,fifth_orbit]

#print axioms XuGap.NativeSchwartz.fifth_orbit
#print axioms XuGap.NativeSchwartz.physical_identifies
end XuGap.NativeSchwartz
