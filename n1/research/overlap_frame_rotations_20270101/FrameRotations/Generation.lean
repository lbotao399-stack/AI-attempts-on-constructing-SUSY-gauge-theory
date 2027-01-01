import FrameRotations.Quarter
import FrameRotations.Slices

/-! An algebraic two-rotation criterion for a multiplicatively closed test set. Inverses are only needed after resolving the individual diagonal legs. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

def core (S : Submonoid G) : Subgroup G where
  carrier := {g | g ∈ S ∧ g⁻¹ ∈ S}
  one_mem' := ⟨S.one_mem,by rw [inv_one]; exact S.one_mem⟩
  mul_mem' := fun {g h} a b => ⟨S.mul_mem a.1 b.1,by
    rw [mul_inv_rev]
    exact S.mul_mem b.2 a.2⟩
  inv_mem' := fun {g} a => ⟨a.2,by rw [inv_inv]; exact a.1⟩

variable {S : Submonoid G}

theorem torus_mem (d : ∀ b z, leg b z ∈ S) (z w : ℂˣ) :
    (Sl2.dg z, Sl2.dg w) ∈ core S := by
  have t (x y : ℂˣ) : (Sl2.dg x, Sl2.dg y) ∈ S := by
    simpa [leg,Prod.mul_def] using S.mul_mem (d true x) (d false y)
  refine ⟨t z w,?_⟩
  have e (x : ℂˣ) : (Sl2.dg x)⁻¹ = Sl2.dg x⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [← Sl2.dg_mul,mul_inv_cancel,Sl2.dg_one])
  simpa only [Prod.inv_mk,e] using t z⁻¹ w⁻¹

theorem together (d : ∀ b z, leg b z ∈ S) (a : first.1 ∈ S) (b : second.1 ∈ S) :
    (turn,turn) ∈ core S := by
  have u : ((1,turn) : G) ∈ S := by
    simpa [leg,first,Prod.mul_def,← Sl2.dg_mul,Sl2.dg_one] using
      S.mul_mem (d true phase⁻¹) a
  have v : ((turn,1) : G) ∈ S := by
    simpa [leg,second,Prod.mul_def,← Sl2.dg_mul,Sl2.dg_one] using
      S.mul_mem (d false phase⁻¹) b
  have t : ((turn,turn) : G) ∈ S := by simpa [Prod.mul_def] using S.mul_mem u v
  have e : ((turn,turn) : G)⁻¹ = (turn,turn) ^ 7 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ']
    exact Prod.ext turn_eighth turn_eighth
  exact ⟨t,e.symm ▸ S.pow_mem t 7⟩

theorem two (a : first.1 ∈ S) (b : second.1 ∈ S)
    (h : ∀ t, (∀ i : ℕ, leg t (phase ^ (8*i)) ∈ S) → ∀ z, leg t z ∈ S) (g : G) :
    g ∈ S := by
  have d : ∀ t z, leg t z ∈ S := by
    intro t
    apply h
    intro i
    rw [pow_mul,leg_pow,leg_pow]
    apply S.pow_mem
    cases t
    · simpa [leg,second,turn_eighth] using S.pow_mem b 8
    · simpa [leg,first,turn_eighth] using S.pow_mem a 8
  exact (show g ∈ core S from Recon.Quarter.gen_top (torus_mem d) rfl rfl (together d a b) g).1

end FrameRotations

#print axioms FrameRotations.torus_mem
#print axioms FrameRotations.together
#print axioms FrameRotations.two
