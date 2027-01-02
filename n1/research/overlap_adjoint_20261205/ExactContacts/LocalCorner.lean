import ExactContacts.SitePenalty

/-!
# A positive-coordinate tree on a neighbourhood that can cross the seam
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def origin (x : Site n) (m : ℕ) : Site n :=
  (x.1-m,x.2.1-m,x.2.2.1-m,x.2.2.2-m)

theorem origin_coord (x : Site n) (m : ℕ) (i : Fin 4) :
    coord (origin x m) i = coord x i - m := by fin_cases i <;> rfl

def distance (x y : Site n) (i : Fin 4) := (coord y i - coord x i).val

variable {x y : Site n} {m : ℕ}

theorem length_bound (h : Near m x y) (i : Fin 4) : distance (origin x m) y i ≤ 2*m := by
  obtain ⟨z,l,u,b⟩ := h i
  have t : coord y i - coord (origin x m) i = ((z+m).toNat:Fin n) := by
    have g : z + m = ((z+m).toNat:ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    have r : (z+m) • (1:Fin n) = ((z+m).toNat:Fin n) := by
      conv_lhs => rw [g]
      rw [natCast_zsmul,nsmul_one]
    rw [origin_coord,b,←r,add_smul,natCast_zsmul,nsmul_one]
    abel
  rw [distance,t,Fin.val_natCast]
  exact (Nat.mod_le _ _).trans (by omega)

theorem distance_increment (x y : Site n) (μ : Fin 4) (h : distance x y μ + 1 < n)
    (i : Fin 4) :
    distance x (advance y μ) i = if i = μ then distance x y i + 1 else distance x y i := by
  rw [distance,LatticeMove.coord_advance]
  split
  · rename_i e
    subst i
    rw [add_sub_right_comm,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n)]
    exact Nat.mod_eq_of_lt h
  rfl

def route (x y : Site n) : List (Fin 4) :=
  List.replicate (distance x y 0) 0 ++ List.replicate (distance x y 1) 1 ++
  List.replicate (distance x y 2) 2 ++ List.replicate (distance x y 3) 3

theorem route_length (h : Near m x y) : (route (origin x m) y).length ≤ 8*m := by
  simp only [route,List.length_append,List.length_replicate]
  linarith only [length_bound h 0,length_bound h 1,length_bound h 2,length_bound h 3]

end ExactContacts.Fluctuation
