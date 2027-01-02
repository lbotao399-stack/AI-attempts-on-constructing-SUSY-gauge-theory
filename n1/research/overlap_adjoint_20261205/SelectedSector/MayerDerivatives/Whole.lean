import MayerDerivatives.Gaussian

/-! All derivatives of the literal product, before integrating over the same joint marginal. The sum of the individual speed bounds pays all allocations of the derivatives. -/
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

def Joint (T : Matrix I I ℝ) (D : ℝ) (V : Config m)
    (h : Fin n → Link m → Fin 3 → ℝ) (F : (I → ℝ) → Config m → ℂ) : Prop :=
  (∀ z, regular 1 (F z) h V) ∧ Continuous (fun z => successive 1 (F z) h V) ∧
    Bound T D (fun z => successive 1 (F z) h V)

omit [Fintype I] [DecidableEq I] in
theorem speed_nn (N P : ℕ) (o : ActualNativeFaceSelectorBall851.Site m)
    (loc : I ↪ Coordinate (l*m)) (q : RatioLabel (Coordinate (l*m)) I) :
    0 ≤ speed N P o loc q :=
  mul_nonneg (zero_le_one.trans (one N)) tau_nn

include hk ht cap b in
theorem whole (e : Estimate N P o V h Y a O β g loc p) (le : n ≤ N) :
    Joint T ((∑ i, speed N P o loc (lab i))^n * total lab p K) V h
      (fun z Z => ∏ i, selectedRatioMayer (Y Z) O (a Z) β g loc lab i z) := by
  let F := fun i z Z => selectedRatioMayer (Y Z) O (a Z) β g loc lab i z
  let A := fun i => speed N P o loc (lab i)
  let W := fun i => actualRatioEnvelope (ratioEndpoints (lab i)) (p (lab i))
  have u (i) := endpoint lab e b.1 b.2.1 i
  have v : Mark N V h (∑ i, A i) (fun z => ∏ i, W i z) (fun z Z => ∏ i, F i z Z) :=
    ⟨Smooth.product _ F fun i _ => (u i).1,
      fun z => product _ (fun i => F i z) A (fun i => W i z) fun i _ => (u i).2 z⟩
  have d := v.read le
  have hn : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => speed_nn _ _ _ _ _
  exact ⟨fun z => (d.2 z).1,d.1,gaussian lab hk ht cap b (pow_nonneg hn _) d.1
    (fun z => (d.2 z).2)⟩

end
end XuGap.MayerDerivatives
#print axioms XuGap.MayerDerivatives.Joint
#print axioms XuGap.MayerDerivatives.speed_nn
#print axioms XuGap.MayerDerivatives.whole
