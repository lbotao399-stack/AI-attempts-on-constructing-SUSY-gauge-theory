import ExactContacts.GaugeVolume

/-!
# An explicit three-dimensional cube in the SU(2) chord metric
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm

theorem cubeLink (v : Fin 3 → ℝ) (h : ∀ i, 0 ≤ v i ∧ v i ≤ 1/2) :
    ∃ u : SU2, ∀ i : Fin 3, rowFour u i.castSucc = v i := by
  let d := 1 - (v 0)^2 - (v 1)^2 - (v 2)^2
  have t (i) : v i ^ 2 ≤ 1/4 := by
    nlinarith only [(h i).1,(h i).2]
  have p : 0 ≤ d := by unfold d; linarith only [t 0,t 1,t 2]
  let z : ℂ := ⟨v 0,v 1⟩
  let w : ℂ := ⟨v 2,Real.sqrt d⟩
  let A : Mat2 := !![z,w; -conj w,conj z]
  have a : paired A := ⟨rfl,rfl⟩
  have b : A.det = 1 := by
    rw [paired_value a,←Complex.ofReal_one,Complex.ofReal_inj]
    change ‖z‖^2 + ‖w‖^2 = 1
    simp only [Complex.sq_norm,Complex.normSq_apply,z,w,← pow_two,Real.sq_sqrt p]
    unfold d
    ring
  have k : star A = Matrix.adjugate A := by
    rw [Matrix.star_eq_conjTranspose,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,a.1,a.2]
  have u : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff,k,Matrix.mul_adjugate,b,one_smul]
  refine ⟨⟨⟨A,u⟩,b⟩,fun i => ?_⟩
  fin_cases i <;> rfl

theorem chord_entry (u v : SU2) (i : Fin 4) :
    |rowFour u i - rowFour v i| ≤ ‖fundamental u - fundamental v‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,row_distance]
  exact Finset.single_le_sum (f := fun j => (rowFour u j - rowFour v j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem packed_centers (k : ℕ) (a : 0 < k) :
    ∃ F : (Fin 3 → Fin k) → SU2, ∀ i j, i ≠ j →
      1/(2*(k:ℝ)) ≤ ‖fundamental (F i) - fundamental (F j)‖ := by
  let v := fun (i : Fin 3 → Fin k) (l : Fin 3) => ((i l).val:ℝ)/(2*k)
  have h i l : 0 ≤ v i l ∧ v i l ≤ 1/2 := by
    unfold v
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith only [Nat.cast_lt (α:=ℝ) |>.mpr (i l).isLt]
  choose F t using fun i => cubeLink (v i) (h i)
  refine ⟨F,fun i j u => ?_⟩
  obtain ⟨l,b⟩ := Function.ne_iff.mp u
  refine le_trans ?_ (chord_entry _ _ l.castSucc)
  rw [t,t]
  unfold v
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(k:ℝ)),
    div_le_div_iff_of_pos_right (by positivity)]
  rcases lt_or_gt_of_ne b with x|x
  · have e : ((i l).val:ℝ) + 1 ≤ (j l).val := by
      exact_mod_cast (show (i l).val + 1 ≤ (j l).val from x)
    exact le_abs.mpr (.inr (by linarith only [e]))
  have e : ((j l).val:ℝ) + 1 ≤ (i l).val := by
    exact_mod_cast (show (j l).val + 1 ≤ (i l).val from x)
  exact le_abs.mpr (.inl (by linarith only [e]))

end ExactContacts.Marked
