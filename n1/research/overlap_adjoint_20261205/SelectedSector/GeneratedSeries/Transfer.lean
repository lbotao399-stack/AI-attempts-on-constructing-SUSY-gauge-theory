import GeneratedSeries.Modulus

/-! Transfer the whole signed series. Absolute summability on the large space is proved with its true dimension, while the series of signed integrals uses only the marginal dimension. -/
namespace XuGap.GeneratedSeries
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid GaussianProjection
open scoped ENNReal
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    {C Q : Matrix G G ℝ} {β : ℂ} {g : ℝ}
variable {T : Type} [Countable T] {f : T → (I → ℝ) → ℂ} {F : (I → ℝ) → ℂ}

def Transfer (C : Matrix G G ℝ) (loc : I ↪ G) (β : ℂ) (g : ℝ)
    (f : T → (I → ℝ) → ℂ) (F : (I → ℝ) → ℂ) : Prop :=
    let base := originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β
    let big := originalJoinedDensity944 (g^2 • C⁻¹) β
    let A := fun i z => big z * f i (z ∘ loc)
    let h := fun z => big z * F (z ∘ loc)
    let B := fun i z => base z * f i z
    (∀ i, Integrable (A i)) ∧ Summable (fun i => ∫ z, ‖A i z‖) ∧
      (∑' i, ∫ z, ‖A i z‖) = loss β (Fintype.card G) / loss β (Fintype.card I) *
        (∑' i, ∫ z, ‖B i z‖) ∧
      Integrable h ∧ HasSum (fun i => ∫ z, A i z) (∫ z, h z) ∧
      (∀ i, (∫ z, A i z) = ∫ z, B i z) ∧
      (∫ z, h z) = (∫ z, base z * F z) ∧
      (∑' i, ‖∫ z, A i z‖) ≤ ∑' i, ∫ z, ‖B i z‖

theorem transfer (p : C.PosDef) (loc : I ↪ G) (hb : 0 < β.re) (hg : 0 < g)
    (hf : ∀ i, Measurable (f i)) (hF : Measurable F)
    (sum : ∀ z, HasSum (fun i => f i z) (F z))
    (ih : ∀ i, Integrable (fun z =>
      originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β z * f i z))
    (s : Summable fun i => ∫ z,
      ‖originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β z * f i z‖) :
    Transfer C loc β g f F := by
  let big := originalJoinedDensity944 (g^2 • C⁻¹) β
  let base := originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β
  let A := fun i z => big z * f i (z ∘ loc)
  let B := fun i z => base z * f i z
  have e := fun i => scaled p loc hb hg (hf i) (ih i)
  have a : Summable (fun i => ∫ z, ‖A i z‖) := by
    unfold A big
    simp_rw [full_modulus p loc hb hg (hf _)]
    exact s.mul_left _
  have b := MayerSeries.exchange (F:=A) (fun i => (e i).1) a
    (fun z => (sum (z ∘ loc)).mul_left (big z))
  have c := MayerSeries.exchange (F:=B) ih s (fun z => (sum z).mul_left (base z))
  refine ⟨fun i => (e i).1,a,?_,b.1,b.2,fun i => (e i).2,(scaled p loc hb hg hF c.1).2,?_⟩
  · dsimp only
    simp_rw [full_modulus p loc hb hg (hf _),tsum_mul_left]
  apply Summable.tsum_le_tsum _ b.2.summable.norm s
  intro i
  change ‖∫ z, A i z‖ ≤ _
  rw [show (∫ z, A i z) = ∫ z, B i z from (e i).2]
  exact norm_integral_le_integral_norm _

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.Transfer
#print axioms XuGap.GeneratedSeries.transfer
