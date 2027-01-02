import MayerDerivatives.Whole

/-! Each factor may use its own ordered list, center and order up to the prescribed maximum. No factorization of the Gaussian law is used. -/
namespace XuGap.MayerDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (ordered slots regular successive)
open RatioDerivatives (Controlled)
open Filter Topology
open scoped ContDiff
variable {m n N : ℕ} {h : Fin n → Link m → Fin 3 → ℝ} {V : Config m}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B C D x : ℝ} {f : Config m → ℂ}
    {Γ : Type}
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open PhysicalWindows (Coordinate cell roster radius)
open RatioSupport (uniform start)
open RatioDerivatives (Estimate Small)
open LocalRows (tau tau_nn)
open ColumnWeights (project)
open Matrix MeasureTheory
open scoped ENNReal
variable {l P : ℕ} [NeZero l] [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {O : NativeWindowRoster (Coordinate (l*m))}
    {β : ℂ} {g K : ℝ} {loc : I ↪ Coordinate (l*m)}
    {p : RatioLabel (Coordinate (l*m)) I → ℝ}
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) I)
variable [Fintype Γ] {T : Matrix I I ℝ} {t₀ : ℝ}
    (hk : 0 < K) (ht : T.PosDef) (cap : (K • (1 : Matrix I I ℝ)-T).PosSemidef)
    (b : Budget lab p K)

def Separate (T : Matrix I I ℝ) (D : ℝ) (V : Config m) (k : Γ → ℕ)
    (z : ∀ i, Fin (k i) → Link m → Fin 3 → ℝ)
    (F : Γ → (I → ℝ) → Config m → ℂ) : Prop :=
  (∀ i w, regular 1 (F i w) (z i) V) ∧
    Continuous (fun w => ∏ i, successive 1 (F i w) (z i) V) ∧
    Bound T D (fun w => ∏ i, successive 1 (F i w) (z i) V)

include hk ht cap b in
theorem separate (k : Γ → ℕ) (le : ∀ i, k i ≤ N)
    (o : Γ → ActualNativeFaceSelectorBall851.Site m)
    (z : ∀ i, Fin (k i) → Link m → Fin 3 → ℝ)
    (e : ∀ i, Estimate N P (o i) V (z i) Y a O β g loc p) :
    Separate T ((∏ i, speed N P (o i) loc (lab i) ^ k i) * total lab p K) V k z
      (fun i w Z => selectedRatioMayer (Y Z) O (a Z) β g loc lab i w) := by
  have d (i) := (endpoint lab (e i) b.1 b.2.1 i).read (le i)
  have c := continuous_finsetProd (Finset.univ : Finset Γ) (fun i _ => (d i).1)
  refine ⟨fun i w => ((d i).2 w).1,c,gaussian lab hk ht cap b
    (Finset.prod_nonneg fun i _ => pow_nonneg (speed_nn _ _ _ _ _) _) c ?_⟩
  intro w
  rw [norm_prod,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => ((d i).2 w).2)

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.Separate
#print axioms XuGap.MayerDerivatives.separate
