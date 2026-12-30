import YM.CF.Scion.Calm
import YM.CF.Scree.Brief

/-! Proposed actual-lattice coefficient bridge for T11.
The ingredients (Neutral, turn_put, neutrality of GroupD and the typed PressB/ForceB)
are already in PR1639. This file is a draft for replay in the exact pinned v4.32
assembled tree; it is not a proof of the separate full physical trajectory theorem. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Urn
open Finset Fock Scree Pastry Hake Scroll
open scoped Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n]

/-- The exact order-four phase used to detect the same-type quadratic coefficient. -/
def quarterRot : Scree.Rot :=
  ⟨⟨Complex.I, Unitary.mem_iff.mpr ⟨by simp [Complex.I_mul_I], by simp [Complex.I_mul_I]⟩⟩,
    Complex.I_pow_four⟩

/-- The true canonical creator basis is an eigenbasis of the source rotation. -/
lemma lotY_poke_phase (c : Scree.Rot) (S : Finset (LeanV n)) :
    lotY false false (Scree.phaseU n c) (poke S) =
      (∏ i ∈ S, turn c i.1) • poke S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show poke (∅ : Finset (LeanV n))=(1:FC (LeanV n)) from Poly.tag_void _,map_one]
    simp
  | @insert i S hi ih =>
    have he : poke (insert i S)=parity i S • (put i * poke S) := by
      unfold poke; rw [Poly.tag_any _ _ _ hi]; rfl
    rw [he, lonY, map_mul, turn_put, ih, smul_mul_smul_comm, Finset.prod_insert hi]
    simp only [Bool.xor_false,cSignX,smul_smul]
    congr 1; ring

/-- Exact coefficient action on a supported even interaction term. -/
lemma crumb_lotY_phase (c : Scree.Rot) (Y : ribbon n) (S : Finset (LeanV n)) :
    crumb (lotY false false (Scree.phaseU n c) Y.val) S =
      (∏ i ∈ S, turn c i.1) * crumb Y.val S := by
  classical
  have hY : Y.val=∑ T:Finset (LeanV n), crumb Y.val T • poke T := (fineShape Y).allP
  calc
    _ = crumb (lotY false false (Scree.phaseU n c)
          (∑ T:Finset (LeanV n), crumb Y.val T • poke T)) S :=
          congrArg (fun A => crumb (lotY false false (Scree.phaseU n c) A) S) hY
    _ = _ := by
      rw [map_sum,crumb_sum]
      simp_rw [lonY,Bool.xor_false,cSignX,lotY_poke_phase,smul_smul,crumb_scale,chip]
      rw [Finset.sum_eq_single_of_mem S (mem_univ S)]
      · simp; ring
      · intro T hT ht; simp [ht.symm]

/-- A neutral actual local ribbon has no same-type quadratic creator coefficient.
Repeated identical generators are zero by the exterior algebra separately. -/
theorem neutral_same_type_crumb (Y : ribbon n) (h : Neutral Y)
    (b : Bool) (i j : n) (hij : i ≠ j) :
    crumb Y.val {(b,i),(b,j)} = 0 := by
  classical
  let S : Finset (LeanV n) := {(b,i),(b,j)}
  have hr := (Scion.neutral_iff.mp h) quarterRot
  have hp : (∏ u ∈ S, turn quarterRot u.1) = -1 := by
    dsimp [S]
    rw [Finset.prod_insert (by simp [hij])]
    simp only [Finset.prod_singleton]
    cases b <;> simp [turn,quarterRot,Complex.I_mul_I]
  have hc := crumb_lotY_phase quarterRot Y S
  rw [hr,hp,neg_one_mul] at hc
  exact CharZero.eq_neg_self_iff.mp hc

end YM.CF.Urn

namespace YM.CF.Scree
open Fock Lattice Pastry
variable {n : Side}

/-- Actual regular output structure already carries the number-neutral certificate. -/
theorem PressB.no_same_type_mass {p : RG.BudgetPoint} {X : Hub n} {F : InkD n}
    {h v : ℝ} (hF : PressB p X F h v) (V : Pane n)
    (b : Bool) (i j : Single n) (hij : i ≠ j) :
    crumb (F V).val {(b,i),(b,j)} = 0 :=
  Urn.neutral_same_type_crumb (F V) (hF.numberV V) b i j hij

/-- Actual forced output, with its original held read support, is likewise neutral. -/
theorem ForceB.no_same_type_mass {p : RG.BudgetPoint} {X : Force n} {F : Copy n}
    {h v : ℝ} (hF : ForceB p X F h v) (V : Orbit n)
    (b : Bool) (i j : Single n) (hij : i ≠ j) :
    crumb (F V).val {(b,i),(b,j)} = 0 :=
  Urn.neutral_same_type_crumb (F V) (hF.numberV V) b i j hij

/-- A true typed regular output has no local same-type mass coordinates. -/
theorem IncX.no_same_type_mass {Q : Sweep n → Prop} {E : RegBudget n}
    {p : RG.BudgetPoint} {h δ : ℝ} (hE : IncX Q E p h δ) (X : Hub n)
    (V : Pane n) (b : Bool) (i j : Single n) (hij : i ≠ j) :
    crumb (E X V).val {(b,i),(b,j)} = 0 := by
  obtain ⟨v,hv,_⟩ := hE.weight
  exact (hv X).no_same_type_mass V b i j hij

/-- A true typed exceptional output has no local same-type mass coordinates. -/
theorem Dark.no_same_type_mass {Q : Sweep n → Prop} {E : ForceBudget n}
    {p : RG.BudgetPoint} {h δ : ℝ} (hE : Dark Q E p h δ) (X : Force n)
    (V : Orbit n) (b : Bool) (i j : Single n) (hij : i ≠ j) :
    crumb (E X V).val {(b,i),(b,j)} = 0 := by
  obtain ⟨v,hv,_⟩ := hE.weight
  exact (hv X).no_same_type_mass V b i j hij

end YM.CF.Scree
end
