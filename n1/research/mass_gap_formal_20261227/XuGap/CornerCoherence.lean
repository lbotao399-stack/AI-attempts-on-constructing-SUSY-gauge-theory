import XuGap.PairedApprox

/-!
# Coherent fields on all positive real cuts

Integer convergence is sufficient because the approximants use
the same physical polynomial on every band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {X} {e : GapScale} {D : ℝ → H →L[ℂ] H} {r R C : ℝ} {p : Bool} {m : ℕ}

def CoherentSlice (S : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H) :=
  ∀ {c d : ℝ}, 0 < c → c ≤ d → compressed (S.cut (c*e)) (D d) = D c

omit [CompleteSpace H] in
theorem SliceEntry.coherent {P : S.resolution.smooth → S.resolution.smooth → ℂ}
    (h : SliceEntry S e D P) : CoherentSlice S e D := by
  intro c d hc hd
  have he := mul_le_mul_of_nonneg_right hd e.property.1.le
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← (S.cut_band _).hermitian,h d (hc.trans_le hd),h c hc,S.include_twice he,S.include_twice he]

theorem FieldApprox.real_limit (w : FieldApprox X e r p D) (h : CoherentSlice S e D)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => (w.A n).corner e c) atTop (𝓝 (D c)) := by
  have hd : c ≤ 1+↑⌊c⌋₊ := by linarith [Nat.lt_floor_add_one c]
  have hp : Tendsto (fun _ : ℕ => S.cut (c*e)) atTop (𝓝 (S.cut (c*e))) := tendsto_const_nhds
  rw [← h hc hd]
  exact ((hp.mul (w.limit ⌊c⌋₊)).mul hp).congr'
    (Eventually.of_forall fun i => (w.A i).corner_nested e hd)

theorem coherent_of_limit {I : Type} {l : Filter I} [l.NeBot]
    (A : I → CoreField S.resolution.smooth)
    (h : ∀ c : ℝ, Tendsto (fun n => (A n).corner e c) l (𝓝 (D c))) :
    CoherentSlice S e D := by
  intro c d _ hd
  have hp : Tendsto (fun _ : I => S.cut (c*e)) l (𝓝 (S.cut (c*e))) := tendsto_const_nhds
  exact tendsto_nhds_unique (((hp.mul (h d)).mul hp).congr'
    (Eventually.of_forall fun i => (A i).corner_nested e hd)) (h c)

theorem ContinuumSector.point_entry (X : ContinuumSector S L ι) (e : GapScale) (i : ι) :
    SliceEntry S e (X.pointSlice i e) (fun u v => (X.fields.form i).read 0 u v) :=
  fun _ _ _ _ => physicalPoint_element _ _ _ _ _

#print axioms XuGap.SliceEntry.coherent
#print axioms XuGap.FieldApprox.real_limit
#print axioms XuGap.coherent_of_limit
#print axioms XuGap.ContinuumSector.point_entry

end XuGap
