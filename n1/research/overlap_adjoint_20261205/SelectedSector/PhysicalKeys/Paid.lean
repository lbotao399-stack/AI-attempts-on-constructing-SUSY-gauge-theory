import PhysicalKeys.Assembly
import PhysicalKeys.LocalPrices

/-! A component's ordered, signed exterior sum uses the product of local prices. Every factor belongs to its original occurrence, including its full cover and residual length. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)
open OccupiedCover ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m a : ℕ} [NeZero m]
    {U : Ω → Config m} {X : Fin N → Site m} {Z : Y → Site m}
    {D : letter A C k → chains m}

variable {I : Type} (slots : I → List (Fin n))
    (base : I → Finset (ActualNativeFaceSelectorBall851.Site m))
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualExteriorCoefficientRead851
  ActualWickLetterWeight851 ActualWickTablePolynomial851

variable [Fintype Y] [LinearOrder Y] (l : List I) (ordered : l.flatMap slots = List.finRange n)
    (evenSlots : ∀ i, Even (slots i).length) (g : assigned A C k U X Z a D) {h s q B R : ℝ}

def reserved (D : letter A C k → chains m) (τ : assignment A C k key) :=
  Real.exp (((∑ i, (readChains A C k key D τ i).size : ℕ) : ℝ) +
    ∑ i, remainder A C k (τ i))

omit [Fintype Y] in
include g in
theorem reserve_le (τ : assignment A C k key) :
    reserved A C k key D τ ≤ fees A C k key 1 τ := by
  rw [reserved,Nat.cast_sum,← Finset.sum_add_distrib,Real.exp_sum,fees]
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  simpa only [readChains,one_mul] using (g.localReads ⟨key i,τ i⟩).paid

def vertexPayment (s q h : ℝ) (τ : assignment A C k key) (i : I) :=
  ((slots i).map fun j => charge A C k s q h 1 (τ j)/h).prod

omit [Fintype Y] [LinearOrder Y] in
include ordered in
theorem factor_price (s q h : ℝ) (τ : assignment A C k key) :
    payment A C k key s q h 1 τ = (l.map (vertexPayment A C k key slots s q h τ)).prod := by
  let f := fun j => charge A C k s q h 1 (τ j)/h
  have e : ((l.flatMap slots).map f).prod = (l.map (vertexPayment A C k key slots s q h τ)).prod := by
    clear ordered
    induction l with
    | nil => rfl
    | cons i t ih =>
      rw [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]
      rfl
  rw [← e,ordered,List.finRange,List.map_ofFn,List.prod_ofFn]
  simp only [f,Function.comp_apply, Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,payment]

include ordered evenSlots g in
theorem charged_product (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (b : squareRows C.price q)
    (τ : assignment A C k key) (x : Finset Y → Ω) :
    (∑ y, reserved A C k key D τ * ‖actualOutputCoefficient y
      (assembled A C k key slots base l X a D h τ (x y))‖) ≤
      (l.map (vertexPayment A C k key slots s q h τ)).prod := by
  simp only [assembled_coeff A C k key slots base l ordered evenSlots g hh]
  rw [← factor_price A C k key slots l ordered]
  exact (Finset.sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_right
    (reserve_le A C k key g τ) (norm_nonneg _))).trans
    (output_bound A C k key ha hh zero_le_one hs o b τ x)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.reserved
#print axioms XuGap.PhysicalKeys.reserve_le
#print axioms XuGap.PhysicalKeys.vertexPayment
#print axioms XuGap.PhysicalKeys.factor_price
#print axioms XuGap.PhysicalKeys.charged_product
