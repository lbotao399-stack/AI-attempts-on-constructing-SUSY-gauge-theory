import YM.CF.Salt.Dial
import YM.CF.Scion.Vice
import YM.CF.Urn.Still

/-! # Fermion number modulo four in the fluctuation integral

`issue` contracts source fields and fluctuation operators with a propagator. A rotation of the source
and of the operators by a fourth root of unity rotates the result by the same phase. Hence neutral
sources and invariant operators give neutral terms. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace YM.CF.Scion
open Finset Fock Lattice SU Scroll Scree Pastry Stilo Urn Palot Hake Salt
open scoped Matrix.Norms.L2Operator BigOperators Classical
attribute [local instance] opCStarAlgebra
variable {n m u : Type*} [LinearOrder n] [Fintype n] [LinearOrder m] [Fintype m] [LinearOrder u] [Fintype u]

/-- `Neutral` for elements of the operator algebra. -/
def Rests (X : FC (LeanV n)) : Prop := ∀ c : Rot, lotY false false (Scree.phaseU n c) X=X
lemma neutral_iff {Y : ribbon n} : Neutral Y ↔ Rests Y.val := by
  constructor
  · intro h c; exact congrArg Subtype.val (h c)
  · intro h c; exact Subtype.ext (h c)
namespace Rests
variable {A B : FC (LeanV n)}
lemma zero : Rests (0 : FC (LeanV n)) := fun _ => map_zero _
lemma mul (h : Rests A) (g : Rests B) : Rests (A*B) := fun c => by rw [map_mul,h c,g c]
end Rests

lemma suburb_phase (c : Rot) (A : Matrix n m ℂ) : suburban false (Scree.phaseU n c) (Scree.phaseU m c) A=A := by
  unfold suburban
  have h := (Unitary.mem_iff.mp c.val.property).2
  change ((c.val:ℂ) • (1:Op n))*A*star ((c.val:ℂ) • (1:Op m))=A
  rw [star_smul,star_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul,smul_smul]
  rw [show star (c.val:ℂ)*(c.val:ℂ)=1 from (Unitary.mem_iff.mp c.val.property).1,one_smul]
lemma sings_phase (c : Rot) (A : Op n) : sings false (Scree.phaseU n c) A=A := by
  change ((c.val:ℂ) • (1:Op n))*A*star ((c.val:ℂ) • (1:Op n))=A
  rw [star_smul,star_one,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_smul]
  rw [show star (c.val:ℂ)*(c.val:ℂ)=1 from (Unitary.mem_iff.mp c.val.property).1,one_smul]

/-- The contraction commutes with the rotation. -/
theorem rests_issue (Z : n≃m) (P : Ax m u) (Q : Oak m) (h : KindX (soar Q)) {S : FC (LeanV n)}
    (e : spanP (LeanV n) S) (hS : Rests S) {K : FC n} (hK : Still K) :
    Rests (issue (portX Z ⟨mount P,soar Q,h⟩ : Weave n u) S K) := fun c => by
  have t := cloakK Z P Q h P Q h false false (Scree.phaseU m c) (Scree.phaseU n c) (Scree.phaseU u c) S e K
    (by
      ext i j
      change ((c.val:ℂ) • (1:Op n)) i j=((c.val:ℂ) • (1:Op m)) (Z i) (Z j)
      simp only [Matrix.smul_apply,Matrix.one_apply,Z.injective.eq_iff])
    (fun g t => by rw [Bool.xor_false]; exact (suburb_phase (n:=m) (m:=u) c _).symm)
    (fun g z t v _ => by rw [Bool.xor_false,Bool.xor_false]; exact (sings_phase (n:=m) c _).symm)
  dsimp only at t
  rw [t,hS c,hK c]

section
variable {A ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
/-- A linear combination of neutral terms over the incidence order is neutral. -/
lemma neutral_reconL {α : Type*} [SemilatticeSup α] [OrderBot α] [Fintype α] [DecidableEq α] {f : α → ribbon n}
    (h : ∀ a, Neutral (f a)) (a : α) : Neutral (reconL.symm f a) := fun c => by
  let L := (paintR false false (Scree.phaseU n c)).toLinearMap
  have key : reconL (fun a => L (reconL.symm f a))=f := by
    funext b
    have e : view b (reconL.symm f)=f b := recon f b
    change view b (fun a => L (reconL.symm f a))=f b
    calc
      _ = L (view b (reconL.symm f)) := by unfold view; rw [map_sum]
      _ = f b := by rw [e]; exact h b c
  exact congrFun ((LinearEquiv.symm_apply_eq _).mpr key.symm).symm a
variable {J : n → A} {D : LeanV m → A} {X : ι → leaf A} {P : Finset ι}
theorem neutral_vigor (F : ModeW J D X P) (h : ∀ i, Rests (tempo F i)) (i : Crowd A) : Neutral (vigor F i) := by
  unfold vigor; refine neutral_reconL (fun i => ?_) i; exact neutral_iff.mpr (h i)
end
end YM.CF.Scion
end
