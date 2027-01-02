import MaximumWord.Heights

/-! The first rows of the inverse unitary preserve the magnitude of the ordered word and have exactly unit length. -/
namespace XuGap.MaximumWord
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 OrderedBound
open scoped Matrix Matrix.Norms.L2Operator
variable {N k : ℕ} (A W : Matrix (Fin N) (Fin N) ℂ) (e : Wᴴ*W = 1)
    (t : k ≤ N)
local notation "F" => fun i : Fin k => (Wᴴ) (Fin.castLE t i)

include e

theorem read (i : Fin N) : Wᴴ i ᵥ* W = Pi.single i 1 := by
  change (Wᴴ*W) i = _
  rw [e]
  funext l
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

theorem norm_row (i : Fin N) : length (Wᴴ i) = 1 := by
  refine le_antisymm ((row_bound Wᴴ i).trans
    (isometry Wᴴ (by rw [conjTranspose_conjTranspose,_root_.mul_eq_one_comm.mp e]))) ?_
  have z := right (Wᴴ i) W
  rw [read W e,OrderedBound.single] at z
  exact z.trans (mul_le_of_le_one_left (positive _) (isometry W e))

theorem invariant :
    ‖orderedWord N k A F‖ = ‖orderedWord N k (Wᵀ*A*W) (coordinates N k)‖ := by
  have r : rotate F W = coordinates N k := by
    funext i
    exact (read W e _).trans (head i t).symm
  rw [← r,RelativeWord.all_degrees,norm_mul,phase W e,one_mul]

end

/-! One ordered list of unit rows attains the optimized Gram product, with the first k heights and every real spectral test fixed simultaneously. -/
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
open ModeProduct (spectrum frame)
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (E J : Fin N ≃ ι)
local notation "U" => Subtype.val (frame D)
local notation "d" => spectrum D ∘ E
local notation "G" => diagonal (fun i => ((spectrum D (E i)):ℂ))
local notation "V" => Matrix.submatrix (Subtype.val (frame D)) J E
open ActualFiniteSU2OverlapU01
open OrderedBound (length)
variable {k : ℕ} (m : Monotone (spectrum D ∘ E)) (even : Even N)
    (hk : Even k) (u : k ≤ N)

include m even hk u

theorem value (A W : Matrix (Fin N) (Fin N) ℂ) (t : Wᴴ*W=1)
    (s : (Wᵀ*A*W)ᵀ = -(Wᵀ*A*W)) (g : (Wᵀ*A*W)ᴴ*(Wᵀ*A*W) = G)
    (p : SkewPairs.paired (Wᵀ*A*W)) :
    ‖orderedWord N k A (fun i => Wᴴ (Fin.castLE u i))‖ = ModeProduct.leading D k := by
  rw [invariant A W t u]
  apply (pow_left_inj₀ (norm_nonneg _) (ModeProduct.leading_nonneg D k)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [product _ d s g m p even hk u,leading D E m u]

theorem attain (A : Matrix ι ι ℂ) (sk : Aᵀ = -A) (a : Aᴴ*A=Dᴴ*D) :
    ∃ F : Fin k → Fin N → ℂ,
      (∀ i, length (F i) = 1) ∧
      (∀ i (f : ℝ → ℝ), F i ᵥ* (cfc f (star D * D)).submatrix J J =
        (f (d (Fin.castLE u i)):ℂ) • F i) ∧
      ‖orderedWord N k (A.submatrix J J) F‖ = ModeProduct.leading D k := by
  obtain ⟨T,t,c,p⟩ := sorted D E J A sk a m even
  let W := V*T
  have y : Wᴴ*W=1 := combined D E J T t
  refine ⟨fun i => Wᴴ (Fin.castLE u i),fun i => norm_row W y _,?_,?_⟩
  · intro i f
    funext l
    have h := congrArg (fun Z => Z (Fin.castLE u i) l) (action D E J T t c f)
    rw [diagonal_mul] at h
    exact h
  apply value D E m even hk u _ W y _ _ p
  · apply SkewPairs.preserve_skew
    rw [transpose_submatrix,sk]
    rfl
  have z := SkewPairs.preserve_gram _ d T t c (diagonal_form D E J A a)
  unfold W
  rw [transpose_mul,mul_assoc Tᵀ,← mul_assoc _ V T,mul_assoc Tᵀ]
  exact z

end

/-! On the original massless gauge support, the maximal ordered word is the exact comparison product. Its maximizers can be chosen in the k lowest singular slots. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
open OrderedBound (length)
variable {k : ℕ} (hk : Even k) (u : k ≤ slotCount n)
local notation "J" => Equiv.symm (slotOrder n)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "A" => majoranaMatrix U masslessTuning

def order : Fin (slotCount n) ≃ Slot n := (Tuple.sort (d ∘ J)).trans J

theorem monotone : Monotone (d ∘ order U) := Tuple.monotone_sort (d ∘ J)

theorem gram : (A)ᴴ*A = (D)ᴴ*D := by
  rw [majoranaMatrix,massive_zero,conjTranspose_mul,← mul_assoc,mul_assoc (D)ᴴ,
      ← star_eq_conjTranspose charge,PowerTrace.charge_unitary,mul_one]

theorem parity (l : ℕ) : Even (slotCount l) := by
  rw [slotCount_eq]
  exact Even.mul_right (by decide : Even 12) _

omit [NeZero n] in
theorem pull (v : Fin (slotCount n) → ℂ) (M : Op n) (c : ℂ)
    (h : v ᵥ* M.submatrix J J = c • v) :
    (v ∘ slotOrder n) ᵥ* M = c • (v ∘ slotOrder n) := by
  funext j
  have t := congrFun h (slotOrder n j)
  rw [vecMul,dotProduct,← (J).sum_comp]
  simpa [vecMul,dotProduct] using t

include g

theorem bound (F : Fin k → Slot n → ℂ) (b : ∀ i, length (F i) ≤ 1) :
    ‖fieldWord U masslessTuning k F‖ ≤ ModeProduct.leading D k := by
  simpa using ModeProduct.mixed β U g F Finset.univ (fun _ => 1)
    (fun i _ => b i) (fun i h => (h (Finset.mem_univ i)).elim)

include hk u in
theorem maximum :
    ∃ F : Fin k → Slot n → ℂ, (∀ i, length (F i) = 1) ∧
      (∀ i (f : ℝ → ℝ), F i ᵥ* cfc f L = (f (d (order U (Fin.castLE u i))):ℂ) • F i) ∧
      ‖fieldWord U masslessTuning k F‖ = ModeProduct.leading D k := by
  obtain ⟨R,a,b,h⟩ := attain D (order U) J (monotone U) (parity n) hk u A
    (actual_majorana_skew β U g _) (gram U)
  refine ⟨fun i => R i ∘ slotOrder n,?_,fun i f => pull _ _ _ (b i f),?_⟩
  · intro i
    rw [← OrderedBound.relabel (n:=n)]
    simpa using a i
  rw [fieldWord]
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  exact h

include hk u in
theorem greatest :
    IsGreatest {x : ℝ | ∃ F : Fin k → Slot n → ℂ, (∀ i, length (F i) ≤ 1) ∧
      x = ‖fieldWord U masslessTuning k F‖} (ModeProduct.leading D k) := by
  obtain ⟨F,b,_,t⟩ := maximum β U g hk u
  exact ⟨⟨F,fun i => (b i).le,t.symm⟩,by rintro x ⟨R,v,rfl⟩; exact bound β U g R v⟩

end

end
end XuGap.MaximumWord
#print axioms XuGap.MaximumWord.read
#print axioms XuGap.MaximumWord.norm_row
#print axioms XuGap.MaximumWord.invariant
#print axioms XuGap.MaximumWord.value
#print axioms XuGap.MaximumWord.attain
#print axioms XuGap.MaximumWord.order
#print axioms XuGap.MaximumWord.monotone
#print axioms XuGap.MaximumWord.gram
#print axioms XuGap.MaximumWord.parity
#print axioms XuGap.MaximumWord.pull
#print axioms XuGap.MaximumWord.bound
#print axioms XuGap.MaximumWord.maximum
#print axioms XuGap.MaximumWord.greatest
