import MayerRoots.Physical

/-! An insertion may depend on the entire selection, including its common Gaussian variables. The proof uses the dual fourth-power norm. -/
namespace XuGap.MayerRoots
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
open MayerDerivatives (All Joint total speed cost speed_nn)
open MayerSeries (term)
open RatioGas (Control)
open RatioSupport (support)
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open scoped Classical
variable {t₀ α L : ℝ} {H r : ℕ} {T : Matrix I I ℝ}
    (all : All N P V t₀ Y a O β g loc p K)
    (ht : T.PosDef) (cap : (K • (1 : Matrix I I ℝ)-T).PosSemidef)
    (le : n ≤ N) (hz : ∀ i e, ‖h i e‖ ≤ t₀*tau P o e.1)
    (ha : 0 ≤ α) (w : Control (support (cell l m (AxialCopies.center l)) H r loc) r
      (fun i => 2^N*(Real.exp (2+8*K)*p i)) (α+1) L)
variable (F : Finset (RatioLabel (Coordinate (l*m)) I) → (I → ℝ) → ℂ)
    (hc : 0 ≤ C)
    (ins : ∀ v, MemLp (F v) (4/3) (originalGaussianMeasure944 T⁻¹))
    (price : ∀ v, (eLpNorm (F v) (4/3) (originalGaussianMeasure944 T⁻¹)).toReal ≤ C)

def marked (V : Config m) (h : Fin n → Link m → Fin 3 → ℝ)
    (Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (β : ℂ) (g : ℝ) (loc : I ↪ Coordinate (l*m))
    (v : Finset (RatioLabel (Coordinate (l*m)) I)) (z : I → ℝ) : ℂ :=
  successive 1 (fun Z => term (Y Z) O (a Z) β g loc v z) h V

include all in
theorem nonnegative (i : RatioLabel (Coordinate (l*m)) I) : 0 ≤ Real.exp (2+8*K)*p i := by
  let v := (∅ : Finset (RatioLabel (Coordinate (l*m)) I))
  exact mul_nonneg (Real.exp_nonneg _) ((all (Function.Embedding.subtype (· ∈ v))).1.1 i)

include all ht cap le hz ins price in
theorem insertion (v : Finset (RatioLabel (Coordinate (l*m)) I)) :
    let ν := originalGaussianMeasure944 T⁻¹
    let f := fun z => marked V h Y a O β g loc v z * F v z
    Integrable f ν ∧ (∫ z, ‖f z‖ ∂ν) ≤
      C*((∑ i ∈ v, speed N P o loc i)^n * ∏ i ∈ v, (Real.exp (2+8*K)*p i)) := by
  have d := (finite all ht cap le hz v).2.2
  have q : 0 ≤ (∑ i ∈ v, speed N P o loc i)^n * ∏ i ∈ v, (Real.exp (2+8*K)*p i) :=
    mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => speed_nn _ _ _ _ _) _)
      (Finset.prod_nonneg fun i _ => nonnegative all i)
  have b := MayerSeries.insert_bound d.1 d.2 q (ins v)
  exact ⟨b.1,b.2.trans ((mul_le_mul_of_nonneg_left (price v) q).trans_eq (mul_comm _ _))⟩

end
end XuGap.MayerRoots
#print axioms XuGap.MayerRoots.marked
#print axioms XuGap.MayerRoots.nonnegative
#print axioms XuGap.MayerRoots.insertion
