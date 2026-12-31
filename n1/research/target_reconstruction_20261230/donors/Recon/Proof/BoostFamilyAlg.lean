import Recon.Compose.Points
import Recon.Proof.ChainLimit
import Recon.Proof.Damping
import Recon.Proof.Insertion
import Recon.Proof.Rotations
import Recon.Compose.Moves
import Recon.Proof.LabelPoly
import Recon.Proof.PointLinear

/-! # Algebra for the node `BoostFamily`

The labels turned by the complex boost are finite sums with entire coefficients, and the vectors at complex points are multilinear in the labels.
So the vector with turned labels is a finite sum of vectors with fixed labels and entire coefficients. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon.BoostFam

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The boost with a complex parameter, and its transpose. -/
def M (k : Fin 3) (s : ℂ) : SL2 := ⟨boost k s, boost_det k s⟩

def N (k : Fin 3) (s : ℂ) : SL2 := ⟨(boost k s)ᵀ, by rw [Matrix.det_transpose, boost_det]⟩

theorem boost_diff (k : Fin 3) (a b : Fin 2) : Differentiable ℂ fun s => boost k s a b := by
  have c : Differentiable ℂ fun s : ℂ => Complex.cosh (s / 2) := Complex.differentiable_cosh.comp (differentiable_id.div_const 2)
  have d : Differentiable ℂ fun s : ℂ => Complex.sinh (s / 2) := Complex.differentiable_sinh.comp (differentiable_id.div_const 2)
  simp only [boost, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (c.mul_const _).add (d.mul_const _)

/-- At real parameters the conjugate is the transpose. -/
theorem boost_conj (k : Fin 3) (t : ℝ) : (boost k t).map conj = (boost k t)ᵀ := by
  have e : conj ((t : ℂ) / 2) = (t : ℂ) / 2 := by rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have e1 : conj (Complex.cosh ((t : ℂ) / 2)) = Complex.cosh ((t : ℂ) / 2) := by rw [← Complex.cosh_conj, e]
  have e2 : conj (Complex.sinh ((t : ℂ) / 2)) = Complex.sinh ((t : ℂ) / 2) := by rw [← Complex.sinh_conj, e]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Plane.boost0, Plane.boost1, Plane.boost2] <;>
    ext a b <;> fin_cases a <;> fin_cases b <;> simp [e1, e2, -Complex.cosh_add_sinh, -Complex.cosh_sub_sinh]

theorem poly_diff {ι : Type} (p : MvPolynomial ι ℂ) {g : ℂ → ι → ℂ} (hg : ∀ i, Differentiable ℂ fun s => g s i) :
    Differentiable ℂ fun s => p.eval (g s) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using! hp.mul (hg i)

/-- One turned label. -/
theorem label_expand (o : Ops Label) (k : Fin 3) (V : Label) : ∃ (m : ℕ) (W : Fin m → Label) (c : Fin m → ℂ → ℂ), (∀ i, Differentiable ℂ (c i)) ∧
    ∀ s, o.rot (M k s, N k s) V = ∑ i, c i s • W i := by
  obtain ⟨m, W, p, h⟩ := labelPoly o V
  refine ⟨m, W, _, fun i => poly_diff (p i) (g := fun s q => if q.1 then (M k s).1 q.2.1 q.2.2 else (N k s).1 q.2.1 q.2.2) fun q => ?_,
    fun s => h (M k s) (N k s)⟩
  by_cases h : q.1 = true
  · simpa only [h, if_true] using! boost_diff k q.2.1 q.2.2
  · simpa only [h, if_false] using! boost_diff k q.2.2 q.2.1

variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- The vector at a point of the tube as a multilinear map of the labels. -/
def multi (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) {n : ℕ} {z : Fin n → Fin 4 → ℂ} (hz : z ∈ tubeP n) :
    MultilinearMap ℂ (fun _ : Fin n => T.L) T.H :=
  have add (V : Fin n → T.L) (j) (X Y : T.L) : (A n (Function.update V j (X + Y)) z : T.H) =
      A n (Function.update V j X) z + A n (Function.update V j Y) z := by
    simpa using pointLinear T hT κ hκ A hA n V j 1 X Y z hz
  have zero (V : Fin n → T.L) (j) : (A n (Function.update V j 0) z : T.H) = 0 := by simpa using add V j 0 0
  { toFun := fun V => A n V z
    map_update_add' := fun V j X Y => by
      convert add V j X Y
    map_update_smul' := fun V j a X => by
      have := pointLinear T hT κ hκ A hA n V j a X 0 z hz
      rw [add_zero, zero, add_zero] at this
      convert this }

/-- The vector with turned labels is a finite sum with entire coefficients. -/
theorem expand (hT : Core T) (hκ : IsHeat κ) (hA : PointField T κ A) {n : ℕ} (L : ℂ → Fin n → T.L)
    (hL : ∀ j, ∃ (m : ℕ) (W : Fin m → T.L) (c : Fin m → ℂ → ℂ), (∀ i, Differentiable ℂ (c i)) ∧ ∀ s, L s j = ∑ i, c i s • W i) :
    ∃ (ι : Type) (_ : Fintype ι) (W : ι → Fin n → T.L) (c : ι → ℂ → ℂ), (∀ i, Differentiable ℂ (c i)) ∧
      ∀ s, ∀ z ∈ tubeP n, (A n (L s) z : T.H) = ∑ i, c i s • (A n (W i) z : T.H) := by
  choose m W c hc hW using hL
  refine ⟨∀ j, Fin (m j), inferInstance, fun r j => W j (r j), fun r s => ∏ j, c j (r j) s, fun r => ?_, fun s z hz => ?_⟩
  · exact Differentiable.fun_finsetProd fun j _ => hc j (r j)
  · have e : L s = fun j => ∑ i, c j i s • W j i := funext fun j => hW j s
    change multi hT hκ hA hz (L s) = ∑ r : ∀ j, Fin (m j), (∏ j, c j (r j) s) • multi hT hκ hA hz fun j => W j (r j)
    rw [e, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => (multi hT hκ hA hz).map_smul_univ (fun j => c j (r j) s) fun j => W j (r j)

/-! ### Points -/

theorem cboost_diff (k : Fin 3) {n : ℕ} (z : Fin n → Fin 4 → ℂ) : Differentiable ℂ fun s => cboost k s z := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  have c := Complex.differentiable_cosh
  have d := Complex.differentiable_sinh
  unfold cboost
  split_ifs
  · exact (c.mul_const _).add (d.mul_const _)
  · exact (d.mul_const _).add (c.mul_const _)
  · exact differentiable_const _

theorem cboost_cont (k : Fin 3) (n : ℕ) : Continuous fun p : ℂ × (Fin n → Fin 4 → ℂ) => cboost k p.1 p.2 := by
  refine continuous_pi fun j => continuous_pi fun μ => ?_
  have c : Continuous fun p : ℂ × (Fin n → Fin 4 → ℂ) => Complex.cosh p.1 := Complex.continuous_cosh.comp continuous_fst
  have d : Continuous fun p : ℂ × (Fin n → Fin 4 → ℂ) => Complex.sinh p.1 := Complex.continuous_sinh.comp continuous_fst
  unfold cboost
  split_ifs <;> fun_prop

/-- The Euclidean rotation of the time axis into the axis `k`. -/
def spinPt (k : Fin 3) (t : ℝ) : E4 → E4 := Plane.turn (fun s => if s = k then 1 else 0) t

theorem spinPt_euc (k : Fin 3) (t : ℝ) (x : E4) : euc (spinPt k t x) = boost k (t * I) * euc x * boost k (t * I) := by
  rw [spinPt, Plane.euc_turn (by simp), Plane.boost_half]

theorem spinPt_time (k : Fin 3) (t : ℝ) (x : E4) : spinPt k t x 0 = Real.cos t * x 0 + Real.sin t * x k.succ := by
  simp [spinPt, Plane.turn]

theorem spinPt_euclid (k : Fin 3) (t : ℝ) {n : ℕ} (x : Fin n → E4) : euclid (fun j => spinPt k t (x j)) = cboost k (t * I) (euclid x) :=
  (boostGeometry k).2.1 t n x _ fun j => spinPt_euc k t (x j)

end Recon.BoostFam
