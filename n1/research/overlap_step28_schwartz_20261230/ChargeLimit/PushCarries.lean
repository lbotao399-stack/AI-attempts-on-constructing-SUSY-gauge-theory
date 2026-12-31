import ChargeLimit.PushTotal
import ChargeLimit.PushZero

/-! A mark inserted to the right of an arbitrary external source.
Keep the complete conditional polynomial, before the Berezin integral. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

abbrev Coarse (N : ℕ+) := GaugeField N → Grassmann N

structure Carries (cut : Lattice N) (w : Weight N) (O A : Mark N) (R : Coarse N) : Prop where
  tame : Tame (raw cut w (fun U => O U * A U))
  value : ∀ V, F cut w (fun U => O U * A U) V = R V

namespace Carries

theorem linear (h : Carries cut w O A R) (z : ℂ) :
    Carries cut w O (fun U => z • A U) (fun V => z • R V) := by
  let L : Grassmann N →ₗ[ℂ] Grassmann N := z • LinearMap.id
  have k : raw cut w (fun U => O U * z • A U) =
      fun U => L (raw cut w (fun U => O U * A U) U) := by
    funext U
    simp only [L,LinearMap.smul_apply,LinearMap.id_apply,raw,weight,mul_smul_comm]
    exact smul_comm _ _ _
  constructor
  · rw [k]; exact h.tame.map L
  intro V
  rw [F,k,mean_map h.tame,← h.value]
  rfl

theorem plus (h : Carries cut w O A R) (k : Carries cut w O B S) :
    Carries cut w O (fun U => A U + B U) (fun V => R V + S V) := by
  have m : raw cut w (fun U => O U * (A U + B U)) =
      fun U => raw cut w (fun U => O U * A U) U + raw cut w (fun U => O U * B U) U := by
    funext U
    simp only [raw,weight,mul_add,smul_add]
  constructor
  · rw [m]; exact h.tame.add k.tame
  intro V
  rw [F,m,mean_add h.tame k.tame,← h.value,← k.value]
  rfl

theorem neg (h : Carries cut w O A R) :
    Carries cut w O (fun U => -A U) (fun V => -R V) := by
  simpa only [neg_smul,one_smul] using h.linear (-1)

theorem sub (h : Carries cut w O A R) (k : Carries cut w O B S) :
    Carries cut w O (fun U => A U - B U) (fun V => R V - S V) := by
  simpa only [sub_eq_add_neg] using h.plus k.neg

theorem sum {ι : Type} [Fintype ι] {A : ι → Mark N} {R : ι → Coarse N}
    (h : ∀ j, Carries cut w O (A j) (R j)) :
    Carries cut w O (fun U => ∑ j, A j U) (fun V => ∑ j, R j V) := by
  let X := fun j => raw cut w (fun U => O U * A j U)
  have m : raw cut w (fun U => O U * ∑ j, A j U) = fun U => ∑ j, X j U := by
    funext U
    simp only [X,raw,weight,Finset.mul_sum,Finset.smul_sum]
  have ht (j) : Tame (X j) := (h j).tame
  constructor
  · rw [m]; exact Tame.sum _ ht
  intro V
  apply test_ext
  intro φ
  rw [F,m,mean_coeff (Tame.sum _ ht) false,map_sum]
  simp only [map_sum]
  rw [integral_finsetSum _ (fun j _ => integrable_coeff (on_section (ht j) false V) φ)]
  exact Finset.sum_congr rfl fun j _ => (mean_coeff (ht j) false V φ).symm.trans
    (congrArg φ ((h j).value V))

end Carries

end ChargeLimit.Push
