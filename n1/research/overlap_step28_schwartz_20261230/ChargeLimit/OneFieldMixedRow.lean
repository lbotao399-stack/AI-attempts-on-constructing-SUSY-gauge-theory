import ChargeLimit.OneFieldSplit

/-! Each two-versus-four comparison has mixed bidegree (1,1) in the two current coordinates. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Monomials

lemma mixed_shape {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b c d e f g h : H) (r : ℂ) : Row fun z y _ t =>
    ⟪star z • a + star y • b, star z • c + star y • d⟫_ℂ +
      ⟪z • e + y • f, z • g + y • h⟫_ℂ - t * r := by
  refine (Monomials.mixed (⟪a,c⟫_ℂ + ⟪e,g⟫_ℂ) (⟪a,d⟫_ℂ + ⟪f,g⟫_ℂ)
    (⟪b,c⟫_ℂ + ⟪e,h⟫_ℂ) (⟪b,d⟫_ℂ + ⟪f,h⟫_ℂ) r).congr ?_
  intro z y w t
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,starRingEnd_apply,
    star_star]
  ring

abbrev EnergyIndex (B : TestFamily) :=
  Σ n : ℕ, ↥(B.atRadius n) × Paper.Field × Fin 2 × Fin 2

def comparison (m : Word → ℂ) (q : EnergyIndex B) : Formula :=
  let n := q.1
  let f := q.2.1.val
  let d := q.2.2.1
  let i := q.2.2.2.1
  let j := q.2.2.2.2
  fun z y _ t =>
    gram (entry m) (actR z y i n d f) (actR z y j n d f) +
      gram (entry m) (actL z y j n d f) (actL z y i n d f) -
        t * (2 * ∑ μ, sigma μ i j * vector m d f μ)

lemma compare_iff : (∀ q : EnergyIndex B, comparison m q z y w 1 = 0) ↔ Balance B m z y := by
  constructor
  · intro h d n f i j
    have he := h ⟨n,f,d,i,j⟩
    simpa only [comparison,one_mul,sub_eq_zero] using he
  rintro h ⟨n,f,d,i,j⟩
  simpa only [comparison,one_mul,sub_eq_zero] using h d n f i j

theorem comparison_row (V : Kinematics T) (q : EnergyIndex B) :
    Row (comparison (vacuumNumber V) q) := by
  rcases q with ⟨n,f,d,i,j⟩
  dsimp only [comparison]
  simp only [gram_right _ _ i n d f V j,gram_left _ _ i n d f V j]
  exact mixed_shape ..

end ChargeLimit.OneField
