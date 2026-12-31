import ChargeLimit.BareWords

/-! A quarter rotation acts on the input columns of Z. It need not
preserve each row individually. Only on a row of definite chirality
does the transformed word acquire a scalar phase. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Finite
variable {N : ℕ+} {k : ℕ}

def phase : Paper.Field → ℂ
  | .bilinear _ => -1
  | .strength _ _ α => I ^ (if α.val < 2 then (1 : ℤ) else -1)

def rotate (Z : MatrixZ) : MatrixZ := fun l m => Z l m * phase m

lemma phase_sq (m : Paper.Field) : phase m * phase m = Physical.sign (Physical.parity m) := by
  cases m with
  | bilinear u => simp [phase,Physical.parity,Physical.sign]
  | strength ρ σ α =>
    by_cases ha : α.val < 2 <;> simp [phase,ha,Physical.parity,Physical.sign,Complex.I_mul_I]

theorem rotate_twice {Z : MatrixZ} (h : Graded Z) (l m : Paper.Field) :
    rotate (rotate Z) l m = Physical.sign (Physical.parity l) * Z l m := by
  change Z l m * phase m * phase m = _
  rw [mul_assoc,phase_sq]
  by_cases he : l.fermionic ↔ m.fermionic
  · have hp : Physical.parity l = Physical.parity m := by
      cases l <;> cases m <;> simp_all [Paper.Field.fermionic,Physical.parity]
    rw [hp,mul_comm]
  rw [h l m he,zero_mul,mul_zero]

def Acts (U : GaugeField (N*2)) (F : Grassmann N →ₐ[ℂ] Grassmann N) : Prop :=
  ∀ x l, F (bare x U l) = phase l • bare x U l

variable {U : GaugeField (N*2)} {F : Grassmann N →ₐ[ℂ] Grassmann N}

lemma Acts.raw (h : Acts U F) (Z : MatrixZ) (x : Lattice N) (l : Paper.Field) :
    F (raw Z x U l) = raw (rotate Z) x U l := by
  unfold Finite.raw
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [map_smul,h x m,smul_smul]; rfl

theorem Acts.word (h : Acts U F) (Z : MatrixZ) (w : Sites N) :
    F (rawWord Z U w) = rawWord (rotate Z) U w := by
  simp only [rawWord,map_list_prod,List.map_map,Function.comp_def,h.raw]

def EigenRow (Z : MatrixZ) (l : Paper.Field) : Prop :=
  ∀ m, Z l m ≠ 0 → phase m = phase l

lemma bilinear_eigen {Z : MatrixZ} (h : Graded Z) {l : Paper.Field} (hl : ¬ l.fermionic) :
    EigenRow Z l := by
  intro m hm
  have he : l.fermionic ↔ m.fermionic := of_not_not fun he => hm (h l m he)
  cases l <;> cases m <;> simp_all [Paper.Field.fermionic,phase]

lemma raw_eigen {Z : MatrixZ} {l : Paper.Field} (h : EigenRow Z l)
    (x : Lattice N) (U : GaugeField (N*2)) :
    raw (rotate Z) x U l = phase l • raw Z x U l := by
  unfold raw
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (Z l m * phase m) • _ = _
  by_cases hm : Z l m = 0
  · rw [hm,zero_mul,zero_smul,smul_zero]
  rw [h m hm,mul_comm,smul_smul]

end ChargeLimit.Finite
