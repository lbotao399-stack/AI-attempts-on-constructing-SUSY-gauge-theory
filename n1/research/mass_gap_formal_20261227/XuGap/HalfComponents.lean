import XuGap.DottedDegree

/-!
# Separating the fundamental column and the higher odd powers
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
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
  (h : R.Weights) {D : LeftCasimir P W}
variable (A : DottedContent D)

theorem DottedContent.pairs (s : V) (k : ℕ) :
    h.slice (1/2) (∑ n ∈ Finset.range (2*k), A.degree n s) =
      ∑ i ∈ Finset.range k, A.plus i s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,map_add,map_add,
      ih,A.even_degree h,A.odd_degree h,add_zero,Finset.sum_range_succ]

theorem DottedContent.separate (s : V) :
    ∃ I : Finset ℕ, D.source h s =
      A.plus 0 (D.source h s) + ∑ k ∈ I, A.plus (k+1) (D.source h s) := by
  let v := D.source h s
  obtain ⟨N,e⟩ := A.finite v (D.zero h s) (D.odd h s)
  have k : v = ∑ n ∈ Finset.range (2*(N+1)), A.degree n v := e _ (by omega)
  have a : R.pull 1 v = (Real.exp (1/2):ℂ) • v := by
    simpa only [one_mul] using D.half h s 1
  have b : h.slice (1/2) v = v := h.spectrum.fixes a
  refine ⟨Finset.range N,?_⟩
  exact b.symm.trans ((congrArg (h.slice (1/2)) k).trans
    ((A.pairs h v (N+1)).trans (by rw [Finset.sum_range_succ',add_comm])))

def dottedOne : WeylPair →ₗ[ℂ] SpinSlots 1 (1+1) where
  toFun d i := d i.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem dottedOne_power (d : WeylPair) : dottedOne d = dottedMonomial 1 d := by
  ext ⟨i,j⟩
  fin_cases j <;> simp [dottedOne,dottedMonomial]

theorem dottedOne_zero : dottedOne (spinUnit 0) = dottedBasis 1 0 := by
  ext ⟨i,j⟩
  fin_cases i
  fin_cases j <;> simp [dottedOne,dottedBasis,Pi.single_apply,spinUnit]

#print axioms XuGap.DottedContent.pairs
#print axioms XuGap.DottedContent.separate
#print axioms XuGap.dottedOne_power
#print axioms XuGap.dottedOne_zero

end XuGap
