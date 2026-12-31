import SectorGap.AxialBlocks
import SectorGap.SlotContraction
import SectorGap.QuarticSite

/-!
# A correction in the original polynomial alphabet

The operator is defined in lattice units before scaling and centering.
It uses only the two letters, the spin matrix and the color metric.
There is no link argument in the polynomial transform.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick

def metric : Letter → Letter → ℂ
  | .gluino ds α, .gluino es β => Blocks.kernel ds es * chargeSpin α β
  | _, _ => 0

def parity : Letter → ℂ
  | .gluino _ _ => -1
  | .curv _ _ _ => 1

def pairing (p q : Factor) : ℂ := if p.2 = q.2 then metric p.1 q.1 else 0

def erase (p : Factor) : Raw →ₗ[ℂ] Raw :=
  remove (pairing p) (fun q => parity q.1)

def create (p : Factor) (P : Raw) : Raw :=
  FreeAlgebra.ι ℂ p * P + erase p P

def build : List Factor → Raw
  | [] => 1
  | p :: l => create p (build l)

def correct : Raw →ₗ[ℂ] Raw := onLists build

theorem correct_word (l : List Factor) : correct (word l) = build l :=
  on_letters build l

theorem erase_cons (p q : Factor) (P : Raw) :
    erase p (FreeAlgebra.ι ℂ q * P) =
      pairing p q • P + parity q.1 • (FreeAlgebra.ι ℂ q * erase p P) :=
  remove_cons _ _ _ _

theorem correct_cons (p : Factor) (P : Raw) :
    correct (FreeAlgebra.ι ℂ p * P) = create p (correct P) := by
  induction mem_word P using Submodule.span_induction with
  | mem Q h =>
    obtain ⟨l,rfl⟩ := h
    rw [← word_cons,correct_word,correct_word,build]
  | zero => simp [create]
  | add A B _ _ ha hb =>
    simp only [create,map_add,mul_add] at ha hb ⊢
    rw [ha,hb]
    abel
  | smul c A _ ha =>
    simp only [create,map_smul,mul_smul_comm,smul_add] at ha ⊢
    rw [ha,smul_add]

def Compatible (n : ℕ) : Letter → Letter → Prop
  | .gluino ds _, .gluino es _ => Blocks.Common ds es ∧ ds.length + es.length < n
  | _, _ => True

variable {n : ℕ} [NeZero n] (U : Config n) (x : Site n)

def site : Raw →ₐ[ℂ] Obs n := FreeAlgebra.lift ℂ (factorAt U x)

theorem site_factor (p : Factor) : site U x (FreeAlgebra.ι ℂ p) = factorAt U x p :=
  FreeAlgebra.lift_ι_apply _ _

def action : Factor → Obs n →ₗ[ℂ] Obs n
  | (.gluino ds α,a) => hit (spinDiffs U ds (x,α,a))
  | (.curv _ _ _,_) => 0

theorem ordered_action (p : Factor) (Q : Obs n) :
    order (factorAt U x p * Q + action U x p Q) =
      factorAt U x p * order Q := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),a⟩
  · simp only [action,LinearMap.zero_apply,add_zero,factorAt,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,map_smul]
  exact order_row _ Q

theorem action_cons {p q : Factor} (h : Compatible n p.1 q.1) (Q : Obs n) :
    action U x p (factorAt U x q * Q) =
      pairing p q • Q + parity q.1 • (factorAt U x q * action U x p Q) := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),a⟩
  · simp [action,pairing,metric]
  rcases q with ⟨(⟨es,μ,ν⟩|⟨es,β⟩),b⟩
  · simp [factorAt,pairing,metric,parity,Algebra.algebraMap_eq_smul_one,smul_mul_assoc]
  change Blocks.Common ds es ∧ ds.length + es.length < n at h
  simp only [factorAt,action,hit_row,
    Blocks.contact_kernel U h.1 h.2 (x,α,a) (x,β,b) rfl,
    Quartic.local_contact x (α,a) (β,b),Quartic.link,parity,pairing,metric,neg_one_smul,sub_eq_add_neg]
  by_cases e : a = b <;> simp [e]

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.correct_cons
#print axioms SectorGap.LocalOrder.Wick.ordered_action
#print axioms SectorGap.LocalOrder.Wick.action_cons
