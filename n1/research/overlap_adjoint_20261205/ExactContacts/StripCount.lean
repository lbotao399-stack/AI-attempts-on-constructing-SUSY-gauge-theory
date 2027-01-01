import ExactContacts.TimeAverage

/-!
# Counting all three transverse families, including side two
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}

theorem open_times (n : ℕ) [NeZero n] :
    (Finset.univ.filter (fun i : Fin n => i.val+1 < n)).card = n-1 := by
  let k : Fin n := ⟨n-1,by have := NeZero.pos n; omega⟩
  have e : Finset.univ.filter (fun i : Fin n => i.val+1 < n) = Finset.univ.erase k := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,ne_eq,Fin.ext_iff,k]
    simp only [true_and,and_true]
    have := i.isLt
    omega
  rw [e,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]

theorem strip_count (n : ℕ) [NeZero n] : (strips n).card = 3 * (n-1) * n^3 := by
  have e : strips n =
      ((Finset.univ.filter (fun i : Fin n => i.val+1 < n)) ×ˢ
        (Finset.univ : Finset (Fin n × Fin n × Fin n))) ×ˢ
      (Finset.univ.filter (fun j : Fin 4 => 0 < j)) := by
    ext l
    simp only [strip_mem,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,true_and,and_true]
    exact and_comm
  have a : (Finset.univ.filter (fun j : Fin 4 => 0 < j)).card = 3 := by decide
  rw [e,Finset.card_product,Finset.card_product,a,open_times]
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  ring

theorem strip_split (A : Config n) (R : ℝ) :
    timeProduct (strips n) R A = ∏ x : Site n, ∏ j : Fin 4,
      if 0 < j ∧ x.1.val+1 < n then gaussian R (plaq A x 0 j) else 1 := by
  rw [timeProduct,strips,Finset.prod_filter,Fintype.prod_prod_type]
  rfl

end ExactContacts.Radial
