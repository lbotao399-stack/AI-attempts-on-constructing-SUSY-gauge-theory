import ToVLClaim
import ToVXMove
import OddFaces

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
  {A : Chart T M P} (F : Frame A m) {h : List L → ℂ}

theorem middle (z : ∀ x w, h (translate M x w) = h w)
    (s : ℝ≥0) (hs : 0 < s) (i u : Word R) (p : P) (f : Test) :
    F.scale p * FieldReconstruction.sandwich R h [A.letter p f] (later M s i) (later M s u) =
      internal R i.val * (mark F p i u *
        h (reflected R i.val ++ A.letter p (Deriv.tr (time s) f) :: translate M (time (s+s:ℝ≥0)) u.val)) := by
  have a : (0:ℝ) < (s:ℝ) := hs
  have b : (s:ℝ) < ((s+s:ℝ≥0):ℝ) := by rw [NNReal.coe_add]; exact lt_add_of_pos_right _ a
  have e := move_entry (C := later M) (fun _ _ => rfl) z (A.letter p f) i u (s+s) s a b
    [A.letter p f] (by simp only [count,add_zero,Nat.mod_mod])
  have c : (((s+s:ℝ≥0):ℝ)-(s:ℝ)).toNNReal = s := by
    rw [NNReal.coe_add,add_sub_cancel_left,Real.toNNReal_coe]
  have d : translate M (time s) [A.letter p f] = [A.letter p (Deriv.tr (time s) f)] := by
    change [M.move (time s) (A.letter p f)] = _
    rw [A.shift]
  rw [c,Real.toNNReal_coe,d,List.singleton_append] at e
  rw [e,scalar,mark,F.rows p f 0]
  ring

theorem uniform_band {ψ : ℕ → SpaceTest →ₗ[ℂ] Test} (q : Profiles ψ)
    (s : ℝ≥0) (hs : 0 < s) : ∀ᶠ n in atTop, ∀ g,
      tsupport (Deriv.tr (time s) (ψ n g)) ⊆ band (s+s:ℝ≥0) := by
  filter_upwards [q.2.1 s hs] with n hn
  intro g x hx
  have e := hn g _ (OddLocal.translate_support (ψ n g) x (time s) hx)
  rw [PiLp.sub_apply,show time (s:ℝ) 0 = s by simp [time,EuclideanSpace.single_apply],abs_lt] at e
  change 0 ≤ x 0 ∧ x 0 ≤ ((s+s:ℝ≥0):ℝ)
  rw [NNReal.coe_add]
  constructor <;> linarith

theorem recombine (V : T.L) (g : SpaceTest) (B : T.L →ₗ[ℂ] SpaceTest →ₗ[ℂ] ℂ)
    (c : ℂ) (x : Fin m → ℂ)
    (e : ∀ k, F.scale (F.part V k) * x k = c * B (A.label (F.part V k)) g) :
    ∑ k, F.weight V k * x k = c * B V g := by
  have j := congrArg (fun U => B U g) (F.expansion V)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at j
  rw [← j,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,← e k,← mul_assoc,div_mul_cancel₀ _ (F.nz _)]

#print axioms GapWords.middle
#print axioms GapWords.uniform_band
#print axioms GapWords.recombine
end GapWords
