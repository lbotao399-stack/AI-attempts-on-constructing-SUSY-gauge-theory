import D4Bridge.LabelBuffer

/-! Finite energy corners of both parity components give the original chart product. The identity holds for all cutoffs. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {a w : V} {x y : Spatial}

def chartPair (C : MultipletChart Z F) (x y : Spatial) (a w : V) :=
  J.atPair physicalUnit x y (C.scaledPoint physicalUnit a) (C.scaledPoint physicalUnit w)

def fourParts {E : Type} [Add E] (f : Bool → Bool → E) :=
  (f false false + f false true) + (f true false + f true true)

theorem parity_corners (C : MultipletChart Z F) (h : x ≠ y) (a w : V) :
    chartPair C x y a w = fourParts (parityPair C x y a w) := by
  let r := ‖y-x‖/16
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  have hs : 6*(r+b.rOut) < ‖y-x‖ := by change 6*(r+r) < _; unfold r; linarith
  have hp (p q : Bool) := (Z.pointApprox (C.label p a) physicalUnit hr).summable
    (Z.pointApprox (C.label q w) physicalUnit hr) hs
  have ha := (hp false false).add_right (hp false true)
  have hb := (hp true false).add_right (hp true true)
  change pairSlice J physicalUnit (C.site physicalUnit x a) (C.site physicalUnit y w) = _
  rw [C.site_parts,C.site_parts,(ha.1.add_left hb.1).2,ha.2,hb.2]
  rfl

theorem chart_pair_continuous (C : MultipletChart Z F) (a w : V) (c : ℝ)
    {z : Spatial × Spatial} (h : z.1 ≠ z.2) :
    ContinuousAt (fun z : Spatial × Spatial => chartPair C z.1 z.2 a w c) z := by
  have ht (p q : Bool) := label_continuous Z (C.label p a) (C.label q w) c h
  have hz := ((ht false false).add (ht false true)).add ((ht true false).add (ht true true))
  have he : ∀ᶠ t : Spatial × Spatial in 𝓝 z, t.1 ≠ t.2 :=
    (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h
  apply hz.congr_of_eventuallyEq
  filter_upwards [he] with t he'
  exact congrFun (parity_corners C he' a w) c

#print axioms XuGap.NativeSchwartz.chartPair
#print axioms XuGap.NativeSchwartz.fourParts
#print axioms XuGap.NativeSchwartz.parity_corners
#print axioms XuGap.NativeSchwartz.chart_pair_continuous
end XuGap.NativeSchwartz
