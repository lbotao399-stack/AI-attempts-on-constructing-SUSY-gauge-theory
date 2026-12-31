import ChargeLimit.PlaquetteRows

/-! The signed ordered expectation on all twelve independent components
per site is a nonsingular alternating form. Its determinant does not
depend on the chirality. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


def omega (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => -chargeConj (spin s j) (spin s i)

lemma omega_det (s : Bool) : (omega s).det = 1 := by
  cases s <;> simp [det_fin_two,omega,spin,chargeConj]

lemma omega_alt (s : Bool) (i j : Fin 2) : omega s i j = -omega s j i := by
  cases s <;> fin_cases i <;> fin_cases j <;> simp [omega,spin,chargeConj]

def chiralize {ι : Type} [Fintype ι] [DecidableEq ι] (s : Bool) (G : Matrix ι ι ℝ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  Matrix.kroneckerMap (fun x y => x*y) (Complex.ofRealHom.mapMatrix G) (omega s)

lemma chiralize_apply {ι : Type} [Fintype ι] [DecidableEq ι] (s : Bool) (G : Matrix ι ι ℝ) (i j : ι × Fin 2) :
    chiralize s G i j = (G i.1 j.1 : ℂ) * omega s i.2 j.2 := rfl

lemma chiralize_det {ι : Type} [Fintype ι] [DecidableEq ι] (s : Bool) (G : Matrix ι ι ℝ) :
    (chiralize s G).det = (G.det : ℂ)^2 := by
  rw [chiralize,Matrix.det_kronecker,omega_det,one_pow,mul_one,Fintype.card_fin,
    ← RingHom.map_det]
  rfl

lemma chiralize_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Bool) {G : Matrix ι ι ℝ} (h : G.PosDef) : IsUnit (chiralize s G) := by
  rw [Matrix.isUnit_iff_isUnit_det,chiralize_det,isUnit_iff_ne_zero]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.det_pos.ne')

def twoPoint (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (s : Bool) :
    Matrix (Square N × Fin 2) (Square N × Fin 2) ℂ :=
  Matrix.of fun i j => expectation β c (pair i.1 j.1 (spin s i.2) (spin s j.2))

theorem twoPoint_eq (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ) (s : Bool) :
    twoPoint N β c s = chiralize s (gram N β c) := by
  ext i j : 1
  exact expectation_pair hc hw β (same_spin s i.2 j.2) i.1 j.1

theorem twoPoint_alt (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ) (s : Bool) :
    (twoPoint N β c s)ᵀ = -twoPoint N β c s := by
  ext i j : 1
  rw [twoPoint_eq hc hw,transpose_apply,neg_apply,chiralize_apply,chiralize_apply,
    gram_symm β c j.1 i.1,omega_alt s j.2 i.2,mul_neg]

theorem twoPoint_rank (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ) (s : Bool) :
    (twoPoint N β c s).rank = 12*N.val^4 := by
  rw [twoPoint_eq hc hw,Matrix.rank_of_isUnit _ (chiralize_unit s (positive N β hc)),
    Fintype.card_prod,card,Fintype.card_fin]
  ring

end ChargeLimit.Plaquette
