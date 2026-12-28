import XuGap.UniformSlice

/-!
# Uniform estimates for sums, differences and changes of representative

Agreement at positive external energies suffices.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {r R : ℝ} {p q : Bool} {D F : GapScale → ℝ → H →L[ℂ] H}
  (d : UniformSlice X r p D)

include d in
theorem UniformSlice.congr (h : ∀ e b, 0 < b → D e b = F e b) :
    UniformSlice X r p F := by
  obtain ⟨m,K,H⟩ := d
  refine ⟨m,K,fun e => ?_⟩
  obtain ⟨z⟩ := H e
  have hc : CoherentSlice S e (F e) := by
    intro c b hs hb
    rw [← h e c hs,← h e b (hs.trans_le hb)]
    exact z.compatible hs hb
  let w : FieldApprox X e r p (F e) := {
    A := z.approx.A
    radius := z.approx.radius
    k := z.approx.k
    K := z.approx.K
    growth := z.approx.growth
    limit j := by rw [← h e _ (by positivity : 0 < 1+(j:ℝ))]; exact z.approx.limit j
  }
  exact ⟨w,hc,z.control⟩

include d in
theorem UniformSlice.add (g : UniformSlice X r p F) :
    UniformSlice X r p (D+F) := by
  obtain ⟨m,K,_,h⟩ := d.promote g
  refine ⟨max m m,K+K,fun e => ?_⟩
  obtain ⟨⟨a⟩,⟨b⟩⟩ := h e
  refine ⟨a.approx.add b.approx,?_,?_⟩
  · intro c f hs hf
    simp only [Pi.add_apply,compressed,mul_add,add_mul]
    exact congrArg₂ (· + ·) (a.compatible hs hf) (b.compatible hs hf)
  filter_upwards [a.control,b.control] with n ha hb
  simp only [FieldApprox.add,CoreField.corner_plus]
  exact ha.add hb

include d in
theorem UniformSlice.scale (z : ℂ) :
    UniformSlice X r p (z • D) := by
  obtain ⟨m,K,h⟩ := d
  refine ⟨m,‖z‖*K,fun e => ?_⟩
  obtain ⟨a⟩ := h e
  refine ⟨a.approx.scale z,?_,?_⟩
  · intro c b hs hb
    simp only [Pi.smul_apply,compressed,mul_smul_comm,smul_mul_assoc]
    exact congrArg (fun X => z • X) (a.compatible hs hb)
  filter_upwards [a.control] with n ha
  simp only [FieldApprox.scale,CoreField.corner_scale]
  exact ha.scale z

include d in
theorem UniformSlice.sub (g : UniformSlice X r p F) :
    UniformSlice X r p (D-F) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using d.add (g.scale (-1))

#print axioms XuGap.UniformSlice.congr
#print axioms XuGap.UniformSlice.add
#print axioms XuGap.UniformSlice.scale
#print axioms XuGap.UniformSlice.sub

end XuGap
