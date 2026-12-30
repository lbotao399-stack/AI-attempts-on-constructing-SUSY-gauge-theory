import ApartPrice

/-!
# Seven pairs force an off-diagonal four-slot reading
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open Matrix

theorem off_seven (M : Matrix (Fin 7) (Fin 7) ℂ) {t : ℝ} (small : M.rank ≤ 6)
    (high : ∀ i, t < ‖M i i‖) :
    ∃ i j, i ≠ j ∧ t/6 < ‖M i j‖ := by
  by_contra! h
  have big : IsUnit M := by
    apply M.isUnit_iff_isUnit_det.mpr
    apply isUnit_iff_ne_zero.mpr
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    refine lt_of_le_of_lt ?_ (high i)
    refine (sum_le_sum (s:=univ.erase i) (g:=fun _ => t/6) fun j hj =>
      h i j (mem_erase.mp hj).1.symm).trans_eq ?_
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  rw [M.rank_of_isUnit big,Fintype.card_fin] at small
  omega

def firstSix (u v w f x z : Fields n) : Fin 6 → ℂ :=
  ![minorPair u v x z, minorPair w f x z, minorPair u w x z, minorPair v f x z,
    minorPair u f x z, minorPair v w x z]

def lastSix (u v w f y g : Fields n) : Fin 6 → ℂ :=
  ![-minorPair w f y g, -minorPair u v y g, minorPair v f y g, minorPair u w y g,
    -minorPair v w y g, -minorPair u f y g]

theorem six_terms (u v w f x y z g : Fields n) :
    (∑ i, firstSix u v w f x z i * lastSix u v w f y g i) = fourMinors u v w f x y z g := by
  simp [Fin.sum_univ_succ,firstSix,lastSix,fourMinors,minorPair]
  ring

theorem minors_rank {ι : Type} [Fintype ι] (D : ℂ) (u v w f : Fields n)
    (x y z g : ι → Fields n) (M : Matrix ι ι ℂ)
    (value : ∀ i j, M i j = D * fourMinors u v w f (x i) (y j) (z i) (g j)) :
    M.rank ≤ 6 := by
  let A : Matrix ι (Fin 6) ℂ := fun i t => D * firstSix u v w f (x i) (z i) t
  let B : Matrix (Fin 6) ι ℂ := fun t j => lastSix u v w f (y j) (g j) t
  have h : M = A * B := by
    ext i j
    rw [value,←six_terms,mul_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (A.rank_le_card_width.trans_eq (Fintype.card_fin _))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.off_seven
#print axioms XuGap.MagneticGrid.Centered.six_terms
#print axioms XuGap.MagneticGrid.Centered.minors_rank

/-!
# The leading crossed coefficient on the actual terminal graph
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

variable [NeZero n] {U : Config n} {B D : ℝ} {s : Selection} {K : ℕ}
variable {d : Band U B} {T : BandSlope d} {Z : Reading d m}
variable {l : List (Fields n)} {a : State n} {b : ℝ} {j : ℕ}


def twinRead (i l₁ j l₂ : RootColor n) (a : State n) :=
  ⟪plusKet n,insertField (fieldUnit i 0) (insertField (fieldUnit l₁ 1)
    (insertField (fieldUnit j 0) (insertField (fieldUnit l₂ 1) a)))⟫_ℂ

omit [NeZero n] in
theorem twin_point (i l₁ j l₂ : RootColor n) (a : State n) :
    splitRead (plusKet n) a (fieldUnit i 0) (fieldUnit l₁ 0) (fieldUnit j 0) (fieldUnit l₂ 0) =
      twinRead i l₁ j l₂ a := by
  rw [splitRead,between,unit_pair,unit_pair]
  rfl

omit [NeZero n] in
theorem twin_same (i j : RootColor n) (a : State n) :
    twinRead i i j j a = pairRead i j a := rfl

def twinPair (T : BandSlope d) (i l₁ : RootColor n) (a : State n) :=
  insertField (fieldUnit i 0-T.X (fieldUnit i 0))
    (insertField (fieldUnit l₁ 1-T.X (fieldUnit l₁ 1)) a)

theorem twin_factor (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) (i l₁ j l₂ : RootColor n) (w : List (Source n)) :
    twinRead i l₁ j l₂ (letters (initialLetter d) w (oriented Z u v)) =
      Z.D.det * ⟪filled (columns Z.R),strip (fourColumns u v)
        (twinPair T i l₁ (twinPair T j l₂ (letters (finalLetter T) w (filled (columns Z.R)))))⟫_ℂ := by
  have tr := transport_letters T (graph_transport Z T) w
  have a := raw_transport T (raw_transport T (raw_transport T (raw_transport T tr
    (fieldUnit l₂ 1)) (fieldUnit j 0)) (fieldUnit l₁ 1)) (fieldUnit i 0)
  have h : ∀ z ∈ fourColumns u v ++ columns Z.R, z ∈ physicalPlus n := by
    intro z hz
    rcases List.mem_append.mp hz with r|r
    · exact ((four_allowed d p.left (graph_partner d p.left) p.right
        (graph_partner d p.right) p.un ((fieldJ_norm u).trans p.un)
          p.vn ((fieldJ_norm v).trans p.vn)) z r).1.2
    exact right_plus o _ r
  have k := a.bra _ (fun z hz y => ((physicalPlus n).mem_orthogonal _).mp
    (T.lower y) z (h z hz))
  conv_rhs at k => rw [strip_inner]
  rw [(end_line o p len ne).1,inner_smul_left,starRingEnd_self_apply] at k
  simp only [map_smul,inner_smul_right] at k
  simp only [twinRead,oriented,twinPair,map_smul,inner_smul_right]
  exact k

theorem twin_minors (T : BandSlope d) (p : u ∈ missing d.F) (a : v ∈ missing d.F)
    (b : w ∈ missing d.F) (c : x ∈ missing d.F) (i l₁ j l₂ : RootColor n) :
    fourMinors u v w x (fieldUnit i 0-T.X (fieldUnit i 0)) (fieldUnit l₁ 1-T.X (fieldUnit l₁ 1))
      (fieldUnit j 0-T.X (fieldUnit j 0)) (fieldUnit l₂ 1-T.X (fieldUnit l₂ 1)) =
    fourMinors u v w x (fieldUnit i 0) (fieldUnit l₁ 1) (fieldUnit j 0) (fieldUnit l₂ 1) := by
  simp only [fourMinors,minorPair,fun z => raw_missing T z p,fun z => raw_missing T z a,
    fun z => raw_missing T z b,fun z => raw_missing T z c]

theorem twin_leading (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) (i l₁ j l₂ : RootColor n) :
    twinRead i l₁ j l₂ (oriented Z u v) = Z.D.det *
      fourMinors u (gridJ physicalJ u) v (gridJ physicalJ v)
        (fieldUnit i 0) (fieldUnit l₁ 1) (fieldUnit j 0) (fieldUnit l₂ 1) := by
  have k := empty_column (missing d.F) (columns Z.R) (right_clear ne)
  have y := twin_factor o p len ne T i l₁ j l₂ []
  simp only [letters,LinearMap.id_apply,twinPair,fourColumns] at y
  rw [y,strip_four (k _ p.left) (k _ (graph_partner d p.left))
    (k _ p.right) (k _ (graph_partner d p.right)),twin_minors T p.left
      (graph_partner d p.left) p.right (graph_partner d p.right),inner_smul_right,
    inner_self_eq_norm_sq_to_K,right_filled o]
  simp


theorem twin_off (o : Ordered Z) (p : PairedRead d.F u v) (len : m+4 = 6*n^4)
    (ne : Z.D.det ≠ 0) (T : BandSlope d) (i j : Fin 7 → RootColor n) {t : ℝ}
    (large : ∀ r, t < (pairRead (i r) (j r) (oriented Z u v)).re) :
    ∃ r s, r ≠ s ∧ t/6 < ‖twinRead (i r) (i s) (j r) (j s) (oriented Z u v)‖ := by
  let M : Matrix (Fin 7) (Fin 7) ℂ := fun r s => twinRead (i r) (i s) (j r) (j s) (oriented Z u v)
  exact off_seven M (minors_rank Z.D.det u (gridJ physicalJ u) v (gridJ physicalJ v)
    (fun r => fieldUnit (i r) 0) (fun s => fieldUnit (i s) 1) (fun r => fieldUnit (j r) 0)
    (fun s => fieldUnit (j s) 1) M (fun r s => twin_leading o p len ne T _ _ _ _))
    (fun r => (large r).trans_le (Complex.re_le_norm _))

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.twin_point
#print axioms XuGap.MagneticGrid.Centered.twin_same
#print axioms XuGap.MagneticGrid.Centered.twin_factor
#print axioms XuGap.MagneticGrid.Centered.twin_minors
#print axioms XuGap.MagneticGrid.Centered.twin_leading
#print axioms XuGap.MagneticGrid.Centered.twin_off
