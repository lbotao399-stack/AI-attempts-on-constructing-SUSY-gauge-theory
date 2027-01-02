import ExactContacts.Lift

/-! # A bijection onto all sites of the magnetic cover -/

noncomputable section
open LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked
variable {n : ℕ}

def copyCoord (x : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨if b then x.val else x.val+n,by split <;> omega⟩

def copySite (x : Site n) (s : Fin 4 → Bool) : Site (2*n) :=
  (copyCoord x.1 (s 0),copyCoord x.2.1 (s 1),copyCoord x.2.2.1 (s 2),copyCoord x.2.2.2 (s 3))

theorem coord_copy (x : Site n) (s : Fin 4 → Bool) (i : Fin 4) :
    coord (copySite x s) i = copyCoord (coord x i) (s i) := by fin_cases i <;> rfl

variable [NeZero n]

theorem fold_copy (x : Site n) (s : Fin 4 → Bool) : Magnetic.fold (copySite x s) = x := by
  apply Cover.ext
  intro i
  apply Fin.ext
  rw [Cover.fold_val,coord_copy]
  simp only [copyCoord]
  split
  · exact Nat.mod_eq_of_lt (coord x i).isLt
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt (coord x i).isLt]

theorem copies : Function.Bijective (Function.uncurry (copySite (n:=n))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨x,s⟩ ⟨y,t⟩ e
    change copySite x s = copySite y t at e
    obtain rfl : x = y := by rw [← fold_copy x s,e,fold_copy]
    have w : s = t := by
      funext i
      have z := congrArg (fun u => (coord u i).val) e
      simp only [coord_copy,copyCoord] at z
      have p := NeZero.ne n
      split_ifs at z with a b c <;> simp_all
    rw [w]
  simp [Site,Fintype.card_prod,Fintype.card_fun]
  ring

def sheets (n : ℕ) [NeZero n] : Site n × (Fin 4 → Bool) ≃ Site (2*n) :=
  Equiv.ofBijective (Function.uncurry copySite) copies

def fraction (x : Site n) (i : Fin 4) : ℝ := ((coord x i).val : ℝ)/n

theorem fraction_range (x : Site n) (i : Fin 4) :
    0 ≤ fraction x i ∧ fraction x i ≤ 1 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact ⟨by unfold fraction; positivity, (div_le_one p).mpr
    (by exact_mod_cast (coord x i).isLt.le)⟩

variable {P : Programme} (X : Auxiliary P) (N : ℕ)

theorem chart_copy (x : Site (X.size N)) (s : Fin 4 → Bool) (i : Fin 4) :
    chart X.d (X.pos N (copySite x s)) i =
      if s i then fraction x i - 1 else fraction x i := by
  have e := X.lattice_side N
  have h := P.tr.a_pos N
  have w : 0 < (X.size N : ℝ) := by exact_mod_cast NeZero.pos (X.size N)
  change P.tr.a N * (((coord (copySite x s) (i+1-1)).val : ℝ) - X.size N) / X.d = _
  rw [add_sub_cancel_right,coord_copy,show X.d = (X.size N:ℝ)*P.tr.a N from e.symm]
  simp only [copyCoord,fraction]
  split <;> push_cast <;> field_simp <;> ring

theorem sheet_sum (x : Site (X.size N)) :
    ∑ s : Fin 4 → Bool, sheet X.d (X.pos N (copySite x s)) = 1 := by
  simp only [sheet,chart_copy]
  rw [← Fintype.prod_sum (fun (i : Fin 4) (b : Bool) =>
      share (if b then fraction x i - 1 else fraction x i))]
  refine Finset.prod_eq_one (fun i _ => ?_)
  rw [Fintype.sum_bool]
  exact share_sum (fraction_range x i).1 (fraction_range x i).2

end ExactContacts.Marked
