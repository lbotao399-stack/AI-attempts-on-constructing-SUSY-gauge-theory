import SeedIntegral.Redundant

/-! The physical compulsory product protects each dropped occurrence. No optional shield is counted in its place, even inside a nonlinear exponential. -/
namespace XuGap.SeedIntegral
noncomputable section
open scoped BigOperators

open SeedJets
open SeedBudget
open ActualFiniteSU2OverlapU01
open AxialCopies (bad)
open PatchGap (Plaquette)
open Filter Topology
open FrozenLog (Profile)
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
    (χ : Profile) {c D W : ℝ}
local instance : PseudoMetricSpace (ActualNativeFaceSelectorBall851.Site m) := torus m
open ActualGeneratedComponentIntegrated851 ActualEnergyOccurrence851 ActualSelectedEnergyRoster851
open ActualGeneratedMandatorySplit851
open GroupedPaths
open KernelJets (mandatory)
variable {F B C K A H : Type} [Fintype H] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [DecidableEq C] [DecidableEq F] [DecidableEq B]
    (d : Anchors m F B C K A H) (s : Choices) {J T : Type} [Fintype J] [Fintype T]
    {g₀ g : ℝ} {β : ℂ}
    {ι : Type} (W₀ : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
local notation "G" => geometry l V δ fine block tree r d
local notation "S" => regular l V δ fine block tree r
open MovingWindows (blocks base)
open HeldChart (moving)
open OrderedLinks (ordered slots)
open PhysicalWindows (Coordinate)
open ActualPhysicalWindowResidual851
open Step17Source.Occupied.Marked
variable {n N : ℕ} [Fintype ι] {domain : Set (ι → ℝ)}
    (loc : ι ↪ Coordinate (l*m)) {J₀ : Type} [DecidableEq J₀]
    (links : J₀ ↪ Link (l*m)) (order : J₀ × Fin 3 ≃ ι) (held : Finset J₀)
    (Y₀ : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (a₀ : Config m → Coordinate (l*m) → ℝ) (O : NativeWindowRoster (Coordinate (l*m)))
    (h : Fin n → Link m → Fin 3 → ℝ)
    (physical : Config m → ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := Link (l*m)) (Tag := Site m ⊕ Link m)
      (Pr := Profiles l m (regular l V δ fine block tree r)))
variable {L P M R Y : ℝ} {γ : Type} {rat : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
variable (a₁ : Input (l := l) (m := m) (E := Fin n → ℝ) domain)
    (v : Moving χ (pullback loc links order held Y₀ a₀ O h physical g) a₁ D W c t R N (0 : Fin n → ℝ))
    (cap : ProtectedIntegral.Uniform N c Y)
    (nearness : Near l V δ fine block tree r d)
    (meas : ∀ w, MeasuredOwners ((pullback loc links order held Y₀ a₀ O h physical g) w) domain rat score)
variable {nf nb nc nk na q : ℕ} {p : Comparison} {Z : ℝ}
    (hn : 1 ≤ N) (effective : ‖β*(g:ℂ)^2‖ ≤ s.D)
    (band : Band p g₀ g r t β)
    (locality : LocalRows d nf nb nc nk na)
    (choice : Late l s J T N (multiplicity l (Fintype.card H) nf nb nc nk na) (q+2)
      (coefficient χ N s.D P Y v.noise_pos) g₀ g r t c β)
    (zpos : 0 ≤ Z)
    (hM : M ≤ (1/g)^q*Z) (hR : R ≤ (1/g)^q*Z)
    (row : RowJets d (pullback loc links order held Y₀ a₀ O h physical g) N (0 : Fin n → ℝ) domain M P
      (coefficient χ N s.D P Y v.noise_pos*(1/g)^(q+2)*Z))
    (hr : 3 ≤ r) (small : r*t ≤ 1) (hD : 2*D ≤ 1)
    (hcost : SeedAnnulus.coefficient nc na L ≤ s.outer)
    (source : ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), ∀ z : domain, active (V := V) (δ := δ) (r := r) (fine := fine)
      (block := block) (tree := tree) a₁ D W c t z w →
      Nonempty (ReadAt ((pullback loc links order held Y₀ a₀ O h physical g) w) (standard s) J T β z.val) ∧
      Nonempty (SeedEnergy.Stage d s ((pullback loc links order held Y₀ a₀ O h physical g) w) locality (a₁.held z) (a₁.current z w)
        (a₁.predictor z) D W t L g₀ z.val))
open ActualRatioEndpointEnvelope851
variable [DecidableEq ι] [Fintype J₀] {Γ : Type} [Fintype Γ]
    (lab : Γ ↪ RatioLabel (Coordinate (l*m)) ι)
    {x : RatioLabel (Coordinate (l*m)) ι → ℝ}
    {W₁ D₁ L₁ C₁ B₁ M₁ T₁ E₁ K₁ D₂ : ℝ}
    (le : n ≤ N)
    (sup : MovingWindows.Supply links loc order held N t g W₁ D₁ L₁ C₁ B₁ M₁ T₁ E₁ V h β Y₀ a₀ O domain)
    (joint : MovingRatios.Joint loc lab links order held N V h g β Y₀ a₀ O domain x K₁ D₂)
    (eq : domain = HeldChart.cylinder order held V (blocks Y₀ a₀ O loc order) g)
include cap nearness meas hn effective band locality choice zpos hM hR row hr small hD hcost source le sup joint eq
open Guarded (Record large)
open ProtectedIntegral (Plan Coefficient Form sample bill center)
variable {d' P' : ℕ} {Query Seed Out : Type} [Fintype Out]
    (plan : Plan held (Fin d')) (blocked : Seed → Finset Query)
    (rows : Fin d' → Record Query J₀) {cap' : Fin d' → ℝ} {coeff : Out → Coefficient plan}
    {R' t₀ A₁ : ℝ} {o : ActualNativeFaceSelectorBall851.Site m}
    (radius : 0 < R') (lt : t ≤ 1) (hw : 0 ≤ W₁) (hl : 0 ≤ L₁)
    (scale : t₀ ≤ t*W₁) (hz : ∀ i e, ‖h i e‖ ≤ t₀*LocalRows.tau P' o e.1)
    (same : ∀ i k, loc (order (i,k)) = (links i,k))
    (bound : ∀ i, LocalRows.tau P' o (ColumnWeights.project (loc i)) ≤ L₁)
    (control : HeldChart.Control N E₁) (hB : ∀ i, 0 ≤ cap' i) (old : Finset J₀)
    (mz : ∀ k i, Measurable (fun y : domain =>
      sample plan (coeff k) i (center loc links order held g V Y₀ a₀ O y)))
    (bd : ∀ k i (y : domain), plan.kind i = .exponent →
      ‖sample plan (coeff k) i (center loc links order held g V Y₀ a₀ O y)‖ ≤ cap' i)
    (hit : ∀ y : domain, ∑ k, bill plan (coeff k) (center loc links order held g V Y₀ a₀ O y) ≤ A₁)
    (ev : ∀ (y : domain) k, (∀ i, sample plan (coeff k) i
      (center loc links order held g V Y₀ a₀ O y) ≠ 0) → ∀ j ∈ old, large order.toEmbedding R' y.val j)
    (price : 0 ≤ A₁) (fits : ∀ i, 2*plan.width i*t ≤ HeldChart.radius)
include radius lt hw hl scale hz same bound control hB mz bd hit ev price fits

theorem actual {selected : Finset J₀} (broad : Broad loc links order Y₀ a₀ O h physical g t c selected)
    (drop : Fin d' → Finset J₀)
    (covered_drop : ∀ i, ∀ j ∈ plan.uses i, j ∈ drop i → j ∈ selected ∧ 2*c ≤ plan.width i) :
    Combined loc lab links order held rows old
      (mixed loc links order held plan (seedFactor d physical β) drop g t Y₀ a₀ O coeff)
      (mixedBranch loc links order held plan blocked rows (seedFactor d physical β) drop g t R' Y₀ a₀ O coeff)
      V h g R' β Y₀ a₀ O domain x K₁
      (Z+rate held plan N E₁ W₁ L₁ cap'+D₂)
      (Z+RareIntegral.loss held plan rows N R' t g W₁ D₁ L₁ C₁ B₁ T₁ E₁ cap'+D₂)
      (Real.exp (-p.δ*s.reserve*(t/g)^2*
        (fine.card + (block.card + ((bad V δ).card:ℝ)))/4)*A₁) :=
  remove loc lab links order held plan blocked rows old _ radius drop
    (redundant d loc links order held Y₀ a₀ O h physical plan broad drop covered_drop β)
    (joint_bound χ d s loc links order held Y₀ a₀ O h physical a₁ v cap nearness meas hn effective
      band locality choice zpos hM hR row hr small hD hcost source lab le sup joint eq plan blocked
      rows radius lt hw hl scale hz same bound control hB old mz bd hit ev price fits)

end
end XuGap.SeedIntegral
#print axioms XuGap.SeedIntegral.actual
