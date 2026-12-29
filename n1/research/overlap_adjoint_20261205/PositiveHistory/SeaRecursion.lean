import SeaPairs
import XuGap.MassInvertible
import XuGap.EquationUnits

/-! The full positive-mass Berezin polynomial, ordered as in U01.
The recurrence comes from the actual finite field equation. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1000000

variable {n k : ℕ} [NeZero n] {δ α : Type*}

def rawPair (U : Config n) (m : ℝ) (v u : Slot n → ℂ) : ℂ :=
  (v ᵥ* ((massive U m)⁻¹ * (-charge))) ⬝ᵥ u

theorem mass_equation (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (m : ℝ) (g : r.slots → ℂ) :
    eqDual r g ᵥ* majoranaMatrix U m = equationRow r.spacing m U g := by
  rw [eqDual,Matrix.vecMul_smul,Matrix.vecMul_vecMul,majoranaMatrix,
    ← mul_assoc,charge_inverse,one_mul]
  rfl

theorem all_contacts (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) (m : ℝ)
    (f : Fin k → r.slots → ℂ) (u g : r.slots → ℂ) :
    fieldWord U m (k+2) (extendTest f u (equationRow r.spacing m U g)) =
      (eqDual r g ⬝ᵥ u) * fieldWord U m k f -
      ∑ j, (eqDual r g ⬝ᵥ f j) * fieldWord U m k (Function.update f j u) := by
  rw [← mass_equation r]
  exact field_contact _ _ _ ha _ _ _

theorem pair_inverse (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (v : Slot n → ℂ) :
    (v ᵥ* ((massive U m)⁻¹ * (-charge))) ᵥ* majoranaMatrix U m = v := by
  have ht := Matrix.nonsing_inv_mul (massive U m)
    ((Matrix.isUnit_iff_isUnit_det _).mp (massive_unit β U m ha hm))
  rw [Matrix.vecMul_vecMul,majoranaMatrix,← mul_assoc,
    mul_assoc (massive U m)⁻¹,charge_inverse,mul_one,ht,Matrix.vecMul_one]

theorem raw_step (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
    (f : Fin k → Slot n → ℂ) (u v : Slot n → ℂ) :
    fieldWord U m (k+2) (extendTest f u v) =
      rawPair U m v u * fieldWord U m k f -
      ∑ j, rawPair U m v (f j) * fieldWord U m k (Function.update f j u) := by
  have h := field_contact β m U ha f u (v ᵥ* ((massive U m)⁻¹ * (-charge)))
  rw [pair_inverse β m U ha hm] at h
  exact h

theorem actual_wick (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (z : δ → Slot n → ℂ)
    (d : ℕ) (f : Fin (2*d) → δ) :
    fieldWord U m (2*d) (z ∘ f) =
      wick d f (fun v u => rawPair U m (z v) (z u)) * vacuum U m := by
  induction d with
  | zero =>
    have e : z ∘ f = (fun j : Fin 0 => (Fin.elim0 j : Slot n → ℂ)) := by
      funext j
      exact Fin.elim0 j
    rw [e,fieldWord_empty,wick_empty,one_mul]
  | succ d ih =>
    let a := leading (k := 2*d) f
    let u := penultimate (k := 2*d) f
    let v := finalRow (k := 2*d) f
    have e : z ∘ f = extendTest (z ∘ a) (z u) (z v) := by
      funext i
      refine Fin.addCases (m := 2*d) (n := 2) ?_ ?_ i
      · intro j
        simp [extendTest,a,leading]
      · intro j
        fin_cases j <;> simp [extendTest,u,v,penultimate,finalRow]
    have hu (j : Fin (2*d)) :
        Function.update (z ∘ a) j (z u) = z ∘ Function.update a j u := by
      funext l
      by_cases h : l = j
      · subst l
        simp
      · simp [Function.update_of_ne h]
    rw [e]
    change fieldWord U m (2*d+2) (extendTest (z ∘ a) (z u) (z v)) = _
    rw [raw_step β m U ha hm,wick_step,sub_mul,Finset.sum_mul]
    simp_rw [hu,ih,Function.comp_apply,mul_assoc]
    rfl

/-- The single Pfaffian is outside the sum over independent line heights. -/
theorem actual_resolved_word (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (z : δ → Slot n → ℂ)
    (d : ℕ) (f : Fin (2*d) → δ) (s : Finset α) (X : α → δ → δ → ℂ)
    (hX : ∀ v u, rawPair U m (z v) (z u) = ∑ c ∈ s, X c v u) :
    fieldWord U m (2*d) (z ∘ f) =
      (∑ p ∈ plans d, ∑ h ∈ Fintype.piFinset (fun _ : Fin d => s),
        ∏ i, entries d p f (X (h i)) i) * vacuum U m := by
  rw [actual_wick β m U ha hm,wick_resolved s X _ hX]

#print axioms XuGap.PositiveHistory.mass_equation
#print axioms XuGap.PositiveHistory.all_contacts
#print axioms XuGap.PositiveHistory.pair_inverse
#print axioms XuGap.PositiveHistory.raw_step
#print axioms XuGap.PositiveHistory.actual_wick
#print axioms XuGap.PositiveHistory.actual_resolved_word

end XuGap.PositiveHistory
