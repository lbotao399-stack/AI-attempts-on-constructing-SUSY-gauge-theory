import XuGap.PhysicalCircle

/-!
# Local polynomial control of adjoint fields in both approximation stages
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}
open ContinuousLinearMap
variable {A : LorentzAction S L} {g : L} {z : ℂ} {c : ℝ}

theorem product_adjoint (B D : H →L[ℂ] H) : adjoint (B * D) = adjoint D * adjoint B :=
  ContinuousLinearMap.adjoint_comp B D

theorem JointSpectrum.cut_self (S : JointSpectrum H) (c : ℝ) :
    adjoint (S.cut c) = S.cut c := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [adjoint_inner_right,(S.cut_band c).hermitian]

theorem JointSpectrum.compressed_adjoint (S : JointSpectrum H) (c : ℝ) (B : H →L[ℂ] H) :
    adjoint (compressed (S.cut c) B) = compressed (S.cut c) (adjoint B) := by
  rw [compressed,compressed,product_adjoint,product_adjoint,S.cut_self,mul_assoc]

theorem CoherentSlice.reverse (h : CoherentSlice S e D) :
    CoherentSlice S e (adjointSlice D) := by
  intro b c hb hc
  rw [adjointSlice,← S.compressed_adjoint,h hb hc]
  rfl

def RegularSlice.reverse (h : RegularSlice X e r p D m C) :
    RegularSlice X e r p (adjointSlice D) m C where
  approx := h.approx.reverse
  compatible := CoherentSlice.reverse h.compatible
  control := by
    filter_upwards [h.control] with n hn
    rw [FieldApprox.reverse,← CoreField.corner_star]
    exact hn.star

theorem UniformSlice.reverse {U : GapScale → ℝ → H →L[ℂ] H} (a : UniformSlice X r p U) :
    UniformSlice X r p (fun e => adjointSlice (U e)) := by
  obtain ⟨m,C,h⟩ := a
  exact ⟨m,C,fun e => ⟨(Classical.choice (h e)).reverse⟩⟩

theorem SliceApprox.reverse (a : SliceApprox X e r p D) :
    SliceApprox X e r p (adjointSlice D) := by
  obtain ⟨U,k,K,h,g⟩ := a
  exact ⟨fun n => adjointSlice (U n),k,K,fun j =>
    (adjoint.continuous.tendsto _).comp (h j),
    fun n => ⟨(g n).1.star,⟨(Classical.choice (g n).2).reverse⟩⟩⟩

#print axioms XuGap.product_adjoint
#print axioms XuGap.JointSpectrum.cut_self
#print axioms XuGap.JointSpectrum.compressed_adjoint
#print axioms XuGap.CoherentSlice.reverse
#print axioms XuGap.UniformSlice.reverse
#print axioms XuGap.SliceApprox.reverse

end XuGap
