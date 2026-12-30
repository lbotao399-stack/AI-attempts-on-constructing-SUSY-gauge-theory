import Recon.Stmt.Quarter
import Recon.Proof.QuarterWeights
import Recon.Compose.Free
import Recon.Proof.Grade
import Recon.Proof.Colour

/-!
# What follows from `LatticeRotations`

* `rotationsOnLabels`: the texts `full_turn` and `reflected` of the DAG package. `full_turn` is the fourth power of a quarter turn; this needs that `rot` keeps the labels with field 0 (`Turns`).
* `currentSpinHalf`: `J` is a vector-spinor. The formula holds for the quarter turns by `QuarterCurrent`. In dimension `7/2` the two diagonal quarter turns determine the weights, by
  `ShortDistanceFrame` (the dimensions of the weight spaces are those of the free multiplet) and `weights`. So the formula holds for all diagonal matrices, and these generate the group together
  with one more quarter turn.

[OA overlap_schedule_symmetry_dec26.md, §8 (b), l.569: "it is an intertwiner for the lifts of the proper signed permutations from the spinor representation `d` of the index `α` to the space of the
four conserved currents"]. The note uses `d⊕d̄` and characters, here the weights are enough.
-/

noncomputable section

open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split LatticeDag.NameList LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel (freeM rotA Low inc)
open scoped Kronecker

namespace Recon.Quarter

variable {P : Programme} {E : Euclid P}

/-- **`RotationsOnLabels`** from `LatticeRotations`. -/
theorem rotationsOnLabels (h : LatticeRotations E) (co : ∀ s, Turns (E.G s) (E.o s)) : RotationsOnLabels E where
  reflected := h.reflected
  full_turn s V := by
    have h01 : (0 : Fin 4) ≠ 1 := by decide
    obtain ⟨κ, l⟩ := exists_lift h01
    have k := h.quarter s 0 1 h01 κ l
    have step (U W : Label) (hU : U - W ∈ null (E.G s)) : lquarter 0 1 U - (E.o s).rot κ W ∈ null (E.G s) := by
      have := add_mem (k U) (null_rot_of_turns (co s) κ _ hU)
      rwa [map_sub, sub_add_sub_cancel] at this
    have := step _ _ (step _ _ (step _ _ (k V)))
    rwa [lquarter_four h01, ← Module.End.mul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul, mul_assoc, mul_assoc, lift_four h01 l] at this

/-! ## The formula holds on a subgroup -/

section Group
variable {ι L G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup L] [Module ℂ L] [Group G]

/-- The group elements that act on the vectors `v` with the matrices `a`. -/
def acts (ρ : G →* Module.End ℂ L) (a : G → Matrix ι ι ℂ) (one : a 1 = 1) (mul : ∀ g h, a (g * h) = a h * a g) (v : ι → L) : Subgroup G where
  carrier := {g | ∀ i, ρ g (v i) = ∑ j, a g i j • v j}
  one_mem' i := by simp [one, Matrix.one_apply]
  mul_mem' {g h} hg hh i := by
    rw [map_mul, Module.End.mul_apply, hh i, map_sum]
    simp only [map_smul, hg _, Finset.smul_sum, smul_smul, mul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  inv_mem' {g} hg i := by
    have e : v i = ∑ j, a g⁻¹ i j • ρ g (v j) := by
      have m : a g⁻¹ * a g = 1 := by rw [← mul, mul_inv_cancel, one]
      simp only [hg _, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, m, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    conv_lhs => rw [e]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

end Group

/-- The matrix of a vector-spinor `V_{b b' γ}`. -/
def mat (g : SL2 × SL2) : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := (g.1⁻¹).1 ⊗ₖ ((g.2⁻¹).1 ⊗ₖ (g.1⁻¹).1)

theorem mat_one : mat 1 = 1 := by simp [mat]
theorem mat_mul (g h : SL2 × SL2) : mat (g * h) = mat h * mat g := by
  simp only [mat, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, SpecialLinearGroup.coe_mul, Matrix.mul_kronecker_mul]

/-- The weight of an index: `-1` for `0`, `1` for `1`. -/
def sgn (b : Fin 2) : ℤ := if b = 0 then -1 else 1

theorem dg_inv (z : ℂˣ) (b c) : ((Sl2.dg z)⁻¹).1 b c = if b = c then ((z ^ sgn b : ℂˣ) : ℂ) else 0 := by
  rw [LatticeDag.Ring.inv_dg]
  fin_cases b <;> fin_cases c <;> simp [sgn]

theorem mat_dg (z w : ℂˣ) (i j) : mat (Sl2.dg z, Sl2.dg w) i j = if i = j then ((z ^ (sgn i.1 + sgn i.2.2) * w ^ sgn i.2.1 : ℂˣ) : ℂ) else 0 := by
  obtain ⟨b, b', γ⟩ := i
  obtain ⟨c, c', γ'⟩ := j
  simp only [mat, Matrix.kronecker_apply, dg_inv, Prod.mk.injEq]
  by_cases h1 : b = c <;> by_cases h2 : b' = c' <;> by_cases h3 : γ = γ' <;> simp only [h1, h2, h3, if_true, if_false, and_true, true_and, and_false, false_and, mul_zero, zero_mul]
  rw [_root_.zpow_add]; push_cast; ring

/-! ## The lifts that are used -/

theorem lift_a {κ : SL2 × SL2} (l : IsLift 3 2 κ) : κ = (Sl2.dg ζ⁻¹, Sl2.dg ζ⁻¹) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [l.1]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tm, pauli, Sl2.dg, ζ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.vecMul, dotProduct] <;> ring
  · rw [← transpose_transpose κ.2.1, l.2]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tm, pauli, Sl2.dg, ζ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.vecMul, dotProduct] <;> ring

theorem lift_b {κ : SL2 × SL2} (l : IsLift 1 0 κ) : κ = (Sl2.dg ζ, Sl2.dg ζ⁻¹) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [l.1]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tm, pauli, Sl2.dg, ζ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.vecMul, dotProduct] <;> ring
  · rw [← transpose_transpose κ.2.1, l.2]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tm, pauli, Sl2.dg, ζ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.vecMul, dotProduct] <;> ring

theorem lift_c {κ : SL2 × SL2} (l : IsLift 3 0 κ) : κ.1.1 = turn1 ∧ κ.2.1 = turn1 := by
  constructor
  · rw [l.1]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tm, pauli, turn1, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.vecMul, dotProduct]
  · rw [← transpose_transpose κ.2.1, l.2]; ext i j
    fin_cases i <;> fin_cases j <;> simp [tm, pauli, turn1, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Matrix.vecMul, dotProduct]

/-! ## The spin of the current -/

/-- A vector of dimension at most `7/2` with the right eigenvalues of the two diagonal quarter turns is a weight vector. -/
theorem weight_of_frame {T : Theory} {F : Frame freeM T} (f : F.Free3) (ro : LabelRotations T) {V : T.L} (hV : V ∈ T.dim 7) {l r : ℤ} (hl : |l| + |r| ≤ 3)
    (ha : T.rot (Sl2.dg ζ⁻¹, Sl2.dg ζ⁻¹) V = ((ζ⁻¹ ^ (l + r) : ℂˣ) : ℂ) • V) (hb : T.rot (Sl2.dg ζ, Sl2.dg ζ⁻¹) V = ((ζ ^ (l - r) : ℂˣ) : ℂ) • V) (z w : ℂˣ) :
    T.rot (Sl2.dg z, Sl2.dg w) V = ((z ^ l * w ^ r : ℂˣ) : ℂ) • V := by
  obtain ⟨e, he⟩ := f.same 7
  let u : FreeModel.E 7 := e ⟨V, hV⟩
  have down {g : SL2 × SL2} {c : ℂ} (h : T.rot g V = c • V) : rotA g (inc 7 u) = c • inc 7 u := by
    have := he g ⟨V, hV⟩ (c • ⟨V, hV⟩) h.symm
    rw [map_smul] at this
    rw [← Free.inc_rot Free.grade Free.colour', ← map_smul]
    exact congrArg (inc 7) this.symm
  have k := weights (Free.inc_low u) hl (down ha) (down hb) z w
  have m := ro.rot_dim (Sl2.dg z, Sl2.dg w) _ _ hV
  have : e ⟨_, m⟩ = e (((z ^ l * w ^ r : ℂˣ) : ℂ) • ⟨V, hV⟩) := by
    rw [he _ ⟨V, hV⟩ ⟨_, m⟩ rfl, map_smul]
    refine Free.inc_inj (N := 7) ?_
    rw [map_smul]
    exact (Free.inc_rot Free.grade Free.colour' _ u).trans k
  exact congrArg Subtype.val (e.injective this)

/-- **`CurrentSpinHalf`** from `LatticeRotations`, the condition on the names, and `ShortDistanceFrame`. -/
theorem currentSpinHalf (h : LatticeRotations E) (B : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) {n : Names} (named : Named P n) (q : QuarterCurrent n)
    (dim : ∀ s, EnergyZero (P.limit s).T → ∀ μ γ, (P.limit s).T.J μ γ ∈ (P.limit s).T.dim 7) (frame : ShortDistanceFrame freeM P) : CurrentSpinHalf P := by
  intro s e0
  let T := (P.limit s).T
  obtain ⟨F, f, -, -⟩ := frame s e0 (B s).rotations
  let v : Fin 2 × Fin 2 × Fin 2 → T.L := fun i => T.bi (fun μ => T.J μ i.2.2) i.1 i.2.1
  have sum3 (g : SL2 × SL2) (b b' γ) : ∑ j, mat g (b, b', γ) j • v j =
      ∑ c, ∑ c', ∑ γ', ((g.1⁻¹).1 b c * (g.2⁻¹).1 b' c' * (g.1⁻¹).1 γ γ') • T.bi (fun μ => T.J μ γ') c c' := by
    simp only [Fintype.sum_prod_type, mat, Matrix.kronecker_apply, v, mul_assoc]
  let S := acts T.rot mat mat_one mat_mul v
  have quarter (ρ σ : Fin 4) (hn : ρ ≠ σ) {κ} (l : IsLift ρ σ κ) : κ ∈ S := by
    rintro ⟨b, b', γ⟩
    rw [sum3]
    have r := congrArg (P.limit s).read (q ρ σ hn κ l γ b b')
    have m (V : Label) : (P.limit s).read (lquarter ρ σ V) = T.rot κ ((P.limit s).read V) := by
      refine Eq.trans ?_ ((B s).rot κ V).symm
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, (B s).ker]
      exact h.quarter s ρ σ hn κ l V
    simp only [map_sum, map_smul, m, (named s).J] at r
    simpa only [v, Theory.bi, map_sum, map_smul] using r
  obtain ⟨κa, la⟩ := exists_lift (show (3 : Fin 4) ≠ 2 by decide)
  obtain ⟨κb, lb⟩ := exists_lift (show (1 : Fin 4) ≠ 0 by decide)
  obtain ⟨κc, lc⟩ := exists_lift (show (3 : Fin 4) ≠ 0 by decide)
  have ma := quarter _ _ (by decide) la
  have mb := quarter _ _ (by decide) lb
  rw [lift_a la] at ma
  rw [lift_b lb] at mb
  have diag (z w : ℂˣ) (i) : ∑ j, mat (Sl2.dg z, Sl2.dg w) i j • v j = ((z ^ (sgn i.1 + sgn i.2.2) * w ^ sgn i.2.1 : ℂˣ) : ℂ) • v i := by
    simp only [mat_dg, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have torus (z w) : (Sl2.dg z, Sl2.dg w) ∈ S := fun i => by
    rw [diag]
    refine weight_of_frame f (B s).rotations (LatticeDag.Charges.bi_mem _ (fun μ => dim s e0 μ _) _ _) ?_ ?_ ?_ z w
    · obtain ⟨b, b', γ⟩ := i
      fin_cases b <;> fin_cases b' <;> fin_cases γ <;> simp [sgn]
    · rw [ma i, diag, _root_.zpow_add ζ⁻¹ (sgn i.1 + sgn i.2.2)]
    · rw [mb i, diag, _root_.zpow_sub, _root_.inv_zpow]
  have top := gen_top (S := S) torus (lift_c lc).1 (lift_c lc).2 (quarter _ _ (by decide) lc)
  intro A B γ b b'
  exact (top (A, B) (b, b', γ)).trans (sum3 (A, B) b b' γ)

/-- The dimension of `J`, from the current multiplet of one chirality. -/
theorem J_dim_of_half {T : Theory} {a : ℝ} {r : ℂ} (h : Action.HalfT (Action.withNumbers T a r 0)) (φb : T.φb ∈ T.dim 6) (Rd : ∀ μ, T.R μ ∈ T.dim 6)
    (d : ∀ α k, ∀ V ∈ T.dim k, T.δ α V ∈ T.dim (k + 1) ∧ T.δb α V ∈ T.dim (k + 1)) (μ γ) : T.J μ γ ∈ T.dim 7 := by
  refine LatticeDag.Charges.mem_of_components (X := fun μ => T.J μ γ) _ (fun β β' => ?_) μ
  have e : T.δ γ (T.bi T.R β β') = T.bi (fun μ => T.J μ γ) β β' - (4 * r / 3 * eps γ β) • T.lamb β' := h.δR γ β β'
  change T.bi (fun μ => T.J μ γ) β β' ∈ _
  rw [← sub_add_cancel (T.bi (fun μ => T.J μ γ) β β') ((4 * r / 3 * eps γ β) • T.lamb β'), ← e]
  exact add_mem (d γ 6 _ (LatticeDag.Charges.bi_mem _ Rd _ _)).1 (Submodule.smul_mem _ _ (d β' 6 _ φb).2)

end Recon.Quarter

