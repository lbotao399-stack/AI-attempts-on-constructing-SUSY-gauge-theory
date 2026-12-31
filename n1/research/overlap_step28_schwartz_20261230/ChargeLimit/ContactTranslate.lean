import ChargeLimit.ContactDiagonal
import FiniteTranslations.FiniteTargetCorrelation

/-! The diagonal coefficient is a single number on the whole torus.
The antiperiodic signs cancel on the coincident pair on each axis. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Ordered

lemma transverse_constant {E : Type} (f : Lattice N → E)
    (h : ∀ x i, f (x + unitStep i) = f x) (x : Lattice N) : f x = f 0 := by
  have hu (y : Lattice N) (i : Fin 4) (m : ℕ) : f (y + m • unitStep i) = f y := by
    induction m with
    | zero => rw [zero_smul,add_zero]
    | succ m ih => rw [succ_nsmul,← add_assoc,h,ih]
  let d := fun i => (x i).val • (unitStep (N:=N) i)
  have he : ∑ i, d i = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · change (x i).val • ((unitStep (N:=N) i) i) = x i
      rw [unitStep,Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro j _ hj
      simp [d,unitStep,hj.symm]
    exact fun hn => absurd (Finset.mem_univ i) hn
  suffices ∀ s : Finset (Fin 4), f (∑ i ∈ s, d i) = f 0 by rw [← he]; exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm]
    exact (hu _ i _).trans ih

lemma id_graded : Step17Prep.Finite.PreservesParity 1 := by
  intro l m h
  exact Matrix.one_apply_ne (fun h' => h (h' ▸ Iff.rfl))

variable {c : SU2 → ℝ}

theorem measured_constant (hc : IsCutoff c) (hw : IndexWindow N c)
    (β : ℝ) (i k : Fin 4) (x : Lattice N) :
    measured β c x i k = measured β c (0 : Lattice N) i k := by
  apply transverse_constant (fun y => measured β c y i k) _ x
  intro y μ
  have h := Step17Prep.Finite.expectation_renWord_translate β c μ 1 id_graded
    (doublet i k) (fun _ => y)
  have hz : Step17Prep.Finite.wordSign (Step17Prep.Finite.targetCut N) μ
      (doublet i k) (fun _ => y) = 1 := by
    simp [Step17Prep.Finite.wordSign,Fin.prod_univ_two,doublet,Step17Prep.Finite.fieldSign]
  rw [hz,one_mul] at h
  change expectation β c (letters 1 (doublet i k) (fun _ => y + unitStep μ)) =
    expectation β c (letters 1 (doublet i k) (fun _ => y)) at h
  rw [doublet_repeated,doublet_repeated,coincident_eq hc hw,coincident_eq hc hw] at h
  exact Complex.ofReal_injective h

theorem tori (hc : IsCutoff c) (hw : IndexWindow N c)
    (a β : ℝ) (i k : Fin 4) (f : Points 2 → ℂ) :
    latticeCorrelation (N:=N) a β c 1 (doublet i k) f =
      ((a:ℂ)^4 * (measured β c (0 : Lattice N) i k : ℂ)) *
      (∑ x : Lattice N, (a:ℂ)^4 * f (fun _ => position a x)) := by
  rw [diagonal_formula hc hw,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measured_constant hc hw β i k x]
  ring

end ChargeLimit.Contact
