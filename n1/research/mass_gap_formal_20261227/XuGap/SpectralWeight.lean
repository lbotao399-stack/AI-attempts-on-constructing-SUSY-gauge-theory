import XuGap.TensorProjection

/-!
# An algebraic boost projection valid for all rapidities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable (P : PointParity R)
variable (h : R.Weights)

include h in
theorem PointLorentz.Weights.spectrum : TensorSpectrum (R.pull 1) := by
  intro s
  obtain ⟨I,a,e,k⟩ := h s
  let f := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun i => (Real.exp ((f i).1) : ℂ),fun i => a (f i).1,?_,?_⟩
  · rw [e]
    exact (Finset.sum_attach I a).symm.trans (f.sum_comp (fun i : I => a i.1)).symm
  intro i
  simpa only [one_mul] using k _ (f i).2 1 _ (B.forward_symbol 1)

def PointLorentz.Weights.slice (j : ℝ) : Module.End ℂ V :=
  h.spectrum.project (Real.exp j)

theorem PointLorentz.Weights.slice_eigen {i : ℝ}
    (a : R.pull 1 s = (Real.exp i:ℂ) • s) (j : ℝ) :
    h.slice j s = if i = j then s else 0 := by
  rw [PointLorentz.Weights.slice,h.spectrum.project_eigen a]
  simp only [Complex.ofReal_inj,Real.exp_eq_exp]

theorem PointLorentz.Weights.full (j t : ℝ) (v : V) :
    R.pull t (h.slice j v) = (Real.exp (t*j):ℂ) • h.slice j v := by
  obtain ⟨I,a,e,k⟩ := h v
  rw [e,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have ha : R.pull 1 (a i) = (Real.exp i:ℂ) • a i := by
    simpa only [one_mul] using k _ hi 1 _ (B.forward_symbol 1)
  rw [h.slice_eigen ha]
  split_ifs with ij
  · rw [← ij]
    exact k _ hi t _ (B.forward_symbol t)
  rw [map_zero,smul_zero]

theorem PointLorentz.Weights.charge (v : V) :
    F.rightHook.q (spinUnit 1) (h.slice (1/2) v) =
      h.slice 0 (F.rightHook.q (spinUnit 1) v) := by
  have e := h.spectrum.twist _ (R.pull_charge 1)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') 1 v
  simpa only [PointLorentz.Weights.slice,Real.exp_zero,Complex.ofReal_one,mul_one] using e

#print axioms XuGap.PointLorentz.Weights.spectrum
#print axioms XuGap.PointLorentz.Weights.slice_eigen
#print axioms XuGap.PointLorentz.Weights.full
#print axioms XuGap.PointLorentz.Weights.charge

end XuGap
