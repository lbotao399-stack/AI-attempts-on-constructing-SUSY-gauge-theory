import ChargeLimit.ForestLinear
import ChargeLimit.WhitneySchur

/-! Additive anchored gauge fixing preserves curl and restriction exactly. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

open Whitney (Sites Edges down grad curl edgeMass energy)
open Multiplicative (ofAdd toAdd)
variable {A B : Edges (N*2)} {p : Whitney.Scalar (N*2)}

def potential (A : Edges (N*2)) : Whitney.Scalar (N*2) :=
  fun y => (lift (additive A) y).toAdd

lemma based (A : Edges (N*2)) : Based (potential A) :=
  scalar_based.mp (anchor (additive A))

theorem canonical (A : Edges (N*2)) : TreeFixed (A - grad (potential A)) := by
  rw [← additive_fixed,← shift]
  exact fixed (additive A)

theorem relative (A : Edges (N*2)) : ∃! p, Based p ∧ TreeFixed (A-grad p) := by
  refine ⟨potential A,⟨based A,canonical A⟩,fun p hp => ?_⟩
  have he := unique (U:=additive A) (scalar_based.mpr hp.1)
    (by rw [shift]; exact additive_fixed.mpr hp.2)
  exact congrArg (fun t : Paper.Lattice (N*2) → Multiplicative ℝ => fun y => toAdd (t y)) he

theorem Based.preserve (h : Based p) (A : Edges (N*2)) : down (A-grad p) = down A := by
  have hz : (fun x : Sites N => p (fineSite x)) = 0 := funext h
  rw [Whitney.down_sub,Whitney.down_grad,hz]
  funext i x
  simp [grad,Whitney.diff]

theorem exact_curl (A : Edges N) (p : Whitney.Scalar N) : curl (A-grad p) = curl A := by
  rw [Whitney.curl_sub,Whitney.curl_grad,sub_zero]

lemma TreeFixed.sub (ha : TreeFixed A) (hb : TreeFixed B) : TreeFixed (A-B) := by
  intro x b i h
  rw [Pi.sub_apply,Pi.sub_apply,ha x b i h,hb x b i h,sub_zero]

theorem edge_zero {A : Edges N} (h : edgeMass A ≤ 0) : A = 0 := by
  funext i
  exact Whitney.mass_zero (A i) (le_antisymm
    ((Finset.single_le_sum (f:=fun j => Whitney.mass (A j)) (fun _ _ => Whitney.pos _)
      (Finset.mem_univ i)).trans h) (Whitney.pos _))

theorem stability (ha : TreeFixed A) (hb : TreeFixed B) (hc : down A = down B) :
    edgeMass (A-B) ≤ 32 * Whitney.action (curl A-curl B) := by
  simpa only [energy,Whitney.curl_sub] using
    gap (ha.sub hb) (by rw [Whitney.down_sub,hc,sub_self])

theorem determine (ha : TreeFixed A) (hb : TreeFixed B) (hc : down A = down B)
    (hd : curl A = curl B) : A = B := by
  apply sub_eq_zero.mp
  exact edge_zero ((stability ha hb hc).trans (by simp [hd,Whitney.action,Whitney.mass]))

end ChargeLimit.Forest
