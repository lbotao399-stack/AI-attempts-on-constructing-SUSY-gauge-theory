import XuGap.DottedDiagonal

/-!
# Only one mode survives in each odd degree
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

def DottedContent.slot (n : ℕ) (i : Fin (n+1)) : Module.End ℂ V :=
  (LinearMap.applyₗ (R := ℂ) (dottedBasis n i)).comp (A.blocks n i)

def DottedContent.plus (k : ℕ) : Module.End ℂ V :=
  A.slot (2*k+1) ⟨k,by omega⟩

def DottedContent.degree (n : ℕ) (v : V) := ∑ i, A.slot n i v

theorem DottedContent.weight (n : ℕ) (i : Fin (n+1)) (s : V) (t : ℝ) :
    R.pull t (A.slot n i s) = (Real.exp (t*((n:ℝ)/2 - i.val)):ℂ) • A.slot n i s := by
  change R.pull t (A.blocks n i s (dottedBasis n i)) = _
  rw [(A.covariant _ _ _).diagonal,dottedStretch_slot,map_smul,dotted_power_scale]
  rfl

theorem DottedContent.single (n : ℕ) (i : Fin (n+1)) (s : V) :
    h.slice (1/2) (A.slot n i s) = if n = 2*i.val + 1 then A.slot n i s else 0 := by
  have e := A.weight n i s 1
  rw [one_mul] at e
  rw [h.slice_eigen e]
  have f : ((n:ℝ)/2 - i.val = 1/2) ↔ n = 2*i.val + 1 := by
    constructor
    · intro t
      exact_mod_cast (show (n:ℝ) = 2*i.val+1 by linarith)
    intro t
    have ht : (n:ℝ) = 2*i.val + 1 := by exact_mod_cast t
    linarith
  simp only [f]

theorem DottedContent.even_degree (k : ℕ) (v : V) :
    h.slice (1/2) (A.degree (2*k) v) = 0 := by
  rw [DottedContent.degree,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [A.single h,if_neg (by omega)]

theorem DottedContent.odd_degree (k : ℕ) (v : V) :
    h.slice (1/2) (A.degree (2*k+1) v) = A.plus k v := by
  rw [DottedContent.degree,map_sum,Finset.sum_eq_single_of_mem
    (⟨k,by omega⟩ : Fin (2*k+1+1)) (Finset.mem_univ _)]
  · rw [A.single h,if_pos rfl]
    rfl
  intro i _ hi
  have hn : i.val ≠ k := fun e => hi (Fin.ext e)
  rw [A.single h,if_neg (by omega)]

#print axioms XuGap.DottedContent.weight
#print axioms XuGap.DottedContent.single
#print axioms XuGap.DottedContent.even_degree
#print axioms XuGap.DottedContent.odd_degree

end XuGap
