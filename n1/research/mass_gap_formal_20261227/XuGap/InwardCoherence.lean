import XuGap.AxisField

/-!
# Coherence of each displaced word before the collision

The integer power zero bound suffices in both factors because
the radius is positive and fixed throughout each compression.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {x : Spatial} {u z : WeylPair} {s a d b : V} {c : ℝ}
    (C : MultipletChart Z F)
variable {C} {p : Bool} {v w : V} {r R : ℝ}

theorem MultipletChart.HasParity.coherent_pair (h : C.HasParity p v) (g : C.HasParity p w)
    (hx : x ≠ 0) (hr : 0 < r) :
    CoherentSlice J physicalUnit (C.linePair physicalUnit x (-x) v w r) := by
  intro c e hc he
  have k := (h.bounded.opposite g.bounded (smul_ne_zero hr.ne' hx)).coherent physicalUnit hc he
  simpa only [magnify,physicalUnit,inv_one,mul_one,one_smul,Real.one_rpow,Complex.ofReal_one,
    MultipletChart.linePair,smul_neg] using k

theorem MultipletChart.inward_coherent (hs : C.HasParity false s) (ha : C.HasParity true a)
    (hd : C.HasParity true d) (hb : C.HasParity false b)
    (hx : x ≠ 0) (t : ℝ) :
    CoherentSlice J physicalUnit (fun c => C.logM x s a d b c t) := by
  intro c e hc he
  have h₁ := hb.coherent_pair hs hx (Real.exp_pos t) hc he
  have h₂ := hs.coherent_pair hb hx (Real.exp_pos t) hc he
  have h₃ := hd.coherent_pair ha hx (Real.exp_pos t) hc he
  have h₄ := ha.coherent_pair hd hx (Real.exp_pos t) hc he
  unfold compressed at *
  simp only [logM,lineM,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_sub,sub_mul,h₁,h₂,h₃,h₄]

#print axioms XuGap.MultipletChart.HasParity.coherent_pair
#print axioms XuGap.MultipletChart.inward_coherent

end XuGap
