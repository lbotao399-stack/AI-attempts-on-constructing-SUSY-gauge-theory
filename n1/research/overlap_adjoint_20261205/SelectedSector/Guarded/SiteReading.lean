import Guarded.Reading

/-! Compose the exact equality and the two positive tests with translated physical link locations, the source plateaus and the full remoteness margin. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open GroupedPaths
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr Out J : Type} [Fintype Out] [DecidableEq J]
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype χ]
local instance guardSiteSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : J × χ ↪ ι) (pre : Finset J)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord pre) d x ratio score chart)

open SignedRows RetainedPaths ConnectedGas PhysicalKeys
open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
variable {α s q W Bp δ h η : ℝ} {N l m b r M : ℕ} [NeZero m] [NeZero l]
    {I : Type} [LinearOrder Out] {n : I → ℕ}
    (Ao : Paths chart α (Fin N) Out) (Cp : Paths chart α (Fin N) (Fin N)) (cut : ℕ)
    (key : ∀ i, Fin (n i) ↪ Fin N) (a : chart → I → ℂ)
    (origin : Index) (root : I → Site (l*m)) (old : I → Finset (Site (l*m)))
    {U : chart → ActualFiniteSU2OverlapU01.Config (l*m)}
    {X : Fin N → ActualFiniteSU2OverlapU01.Site (l*m)}
    {Z : Out → ActualFiniteSU2OverlapU01.Site (l*m)}
    {D : letter Ao Cp cut → chains (l*m)}

variable [Fintype J] (links : J ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (blocked : Seed → Finset (Site m)) {R₁ μ : ℝ}
    (target : Finset Out → chart → ℂ)
variable (assignment : assigned Ao Cp cut U X Z r D)
    (ha : 0 ≤ α) (pp : 0 ≤ δ) (pr : 0 < W) (cap : W^3 ≤ h) (hs : 0 ≤ s)
    (hb : 0 ≤ Bp) (cl : W^2 * Real.exp (-((cut+1:ℕ):ℝ)/2) ≤ 1)
    (op : Ao.cap (s/W^3)) (p : Cp.cap (Bp*W^2)) (sq : squareRows Cp.price q)
    (mo : MeasuredOwners V1 chart ratio score)
    (om : pathMeasurable Ao) (pc : pathMeasurable Cp)
    (mc : ∀ i, Measurable (fun u => a u i))
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hc : ∀ z i, ‖a z i‖ ≤ w i)
variable (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (pos : 0 < b) (fine : r ≤ 2*b) (hη : 0 ≤ η)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (X (key i j)) ∈ old i)
    (pay : ∀ u (v : Finset I), (∀ i ∈ v, root i = u) →
      ∑ i ∈ v, Real.exp (coverNumber r (old i)) * w i *
        (widthCost s q 1 Bp/W^3)^n i ≤ η)
    (j : ℕ) (small : (2*(b:ℝ)+1)^4 * hitCost l b (M+600) j ((δ+1)+1) η ≤ 1)
    (posR : 0 < R) (plateau : R < R₁) (strict : R₁ < 2*R) (hp : 0 ≤ μ)
    (delay : 2*ac*Kc*Fintype.card χ +
      4*(μ + Real.log ((2*(b:ℝ)+1)^4 * ((l^4*4:ℕ) : ℝ))) ≤ ac*R^2)

include o data assignment ha pp pr cap hs hb cl op p sq mo om pc mc hw hc fits pos fine hη
    base occ pay small posR plateau strict hp delay in
theorem site_reading [Countable I]
    (eq : ∀ y u, (∑' v : series (PhysicalKeys.roster Ao Cp cut key (s/W^3) q h),
      ordered Ao Cp cut key a v.2 u y) = target y u) :
    reading (β := β) (Q := Q) (ratio := ratio) (score := score)
      (Kc := Kc) (Dc := Dc) (ac := ac) (R := R) (S := S) (k := k)
      (x := x) (c := c) (t := t) G1 V1 coord pre Ao Cp cut key a origin old
      links blocked target (s/W^3) q h M b r j δ η μ R₁ X D := by
  unfold reading
  intro record inner rare guardsByWord Fv Gv ρ hit
  have mi (j) : Measurable (inner j) := radial_measurable coord j chart
  have mr (j) : Measurable (rare j) := radial_measurable coord j chart
  have hi (j u) : inner j u ∈ Set.Icc (0:ℝ) 1 := radial_range coord j _
  have hr (j u) : rare j u ∈ Set.Icc (0:ℝ) 1 := radial_range coord j _
  have ins (j u) : rare j u ≠ 0 → inner j u = 1 :=
    inside coord j u.val posR plateau strict
  have stop (j) (u : chart) : ¬ large coord R u.val j → rare j u = 1 :=
    no_event coord j u.val posR plateau
  have costs : anchorPay root old a r (widthCost s q 1 Bp/W^3) η n := by
    intro u y v hv
    refine le_trans ?_ (pay y v hv)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc u i) (Real.exp_pos _).le) (pow_nonneg (width_nn pr hs hb q) _)
  have signed := all_choices G1 V1 coord pre o data Ao Cp cut key a root old ha pr cap
    hs hb cl op p sq mo om pc mc blocked record inner rare mi mr hi hr ins costs
  dsimp only at signed
  simp_rw [eq] at signed
  refine ⟨signed.1,signed.2,fun i k₀ z => ?_⟩
  have bound : factor (Fintype.card χ) Kc ac R μ * (2*(b:ℝ)+1)^4 *
      Fintype.card (Site l × Fin 4) ≤ 1 := by
    rw [directions,threshold]
    exact Or.inr delay
  exact two_tails G1 V1 coord pre o data Ao Cp cut key a origin root old assignment ha pp
    pr cap hs hb cl op p sq mo om pc mc w hw hc blocked record inner rare mi mr hi hr ins stop
    (links.trans (location l m origin)) (fun _ => Finset.Subset.refl _)
    (fun _ => within origin links M b _) μ bound fits pos fine hη base occ pay j small hp i k₀ z

end
end XuGap.Guarded
#print axioms XuGap.Guarded.site_reading
