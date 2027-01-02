import Guarded.PhysicalRead
import Guarded.Envelope

/-! Use the solved physical transfer and the actual inherited grading before the guard partition. Only coefficient envelopes on the declared regular and forced sets fund the connected tests. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open PhysicalKeys ConnectedGas
open SignedRows RetainedPaths
open GroupedPaths OccupiedCover
open ActualGeneratedComponentIntegrated851 ActualGeneratedOwnerData851
  ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851 ActualSixPhysicalRows851
  ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
  ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped ENNReal
variable {Y Seed F B C K A H Fr De Tag Pr : Type}
    [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B] [Fintype C]
    [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag] [Fintype Pr]
    [DecidableEq C]
    {γ ι κ χ : Type} [DecidableEq κ] [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance guardSolveSeedEq (sites : Seed → Finset Y) (r : ℝ) :
    DecidableEq (originalFullSeedComponent851 sites r) := Classical.decEq _
variable (G1 : ActualOwnerGeometry (Y := Y) (Seed := Seed) (F := F) (B := B) (C := C)
      (K := K) (A := A) (H := H) (Fr := Fr) (De := De) (Tag := Tag) (Pr := Pr))
    (V1 : ActualOwnerValues (Z := ι → ℝ) (F := F) (B := B) (C := C) (K := K)
      (A := A) (H := H) (De := De) (Tag := Tag) (Pr := Pr))
variable {β : ℂ} {c t : ℝ} {chart : Set (ι → ℝ)}
variable {Kc Dc ac R S B₀ : ℝ} {k : ℕ} (coord : κ × χ ↪ ι) (pre : Finset κ)
    {Q C0 : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
    (o : RealizedOwners G1 V1 β c t chart)
    (data : GaussianData Q C0 β Kc Dc ac R S k (embed coord pre) d x ratio score chart)

open OriginalActualThreeListArgumentMatrices948
variable {f g J I : Type} [Fintype I] [Fintype f] [Fintype g] [Fintype J] [DecidableEq f] [DecidableEq g]
    [DecidableEq J] [LinearOrder (SignedSlot g)] {α q h : ℝ}
    {V : Transfer chart f g J} {D : chart → Matrix (f ⊕ g) J ℂ}
    {n : I → ℕ} (key : ∀ i, Fin (n i) ↪ SignedSlot f) (a : chart → I → ℂ)

open ActualFiniteSU2OverlapU01
variable {m l : ℕ} [NeZero m] [NeZero l] {U : chart → Config (l*m)} {xf : f → ActualFiniteSU2OverlapU01.Site (l*m)}
    {yg : g → ActualFiniteSU2OverlapU01.Site (l*m)} {zj : J → ActualFiniteSU2OverlapU01.Site (l*m)} {r b rp rm sj p : ℝ} {w : J → ℝ}
    {A₀ : chart → Matrix J (f ⊕ g) ℂ} {Q₀ : chart → Matrix (f ⊕ g) J ℂ}
    {T : chart → Matrix J J ℂ}
    {W : Paths chart α (f ⊕ g) J} {E : Paths chart α J J}
    {B' Pplus J₀ Pc Pminus P : Paths chart α f f}
    {AF : Paths chart α J f} {AG : Paths chart α J g}

open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851
variable {b₀ M r₀ : ℕ} (origin : Index)
    (root : I → ActualNativeFaceSelectorBall851.Site (l*m))
    (old : I → Finset (ActualNativeFaceSelectorBall851.Site (l*m)))
    (forced : I → Prop) {δ ηr ηf : ℝ}

variable (links : κ ↪ ActualFiniteSU2OverlapU01.Link (l*m))
    (blocked : Seed → Finset (ActualNativeFaceSelectorBall851.Site m)) {R₁ μ : ℝ}

include o data in
theorem guarded_gas
    (pp : 0 ≤ δ) (fits : 2*((δ+1)+1)*(tileCount (M+600):ℝ) ≤ l)
    (radius : 0 < r₀) (reserve : 8*1 ≤ α*r₀)
    (fit : (⌈2*Real.log (r^2)⌉₊ : ℝ)+1 ≤ α*r₀)
    (pos : 0 < b₀) (fineRange : r₀ ≤ 2*b₀)
    (base : ∀ i, root i ∈ old i) (occ : ∀ i j, anchor (slotSite xf (inherited f (key i j))) ∈ old i)
    (env : I → ℝ) (nn : ∀ i, 0 ≤ env i)
    (hc : ∀ u i, ‖weighted (d := n) h a u i‖ ≤ env i)
    (regular : ∀ y (v : Finset I), (∀ i ∈ v, ¬ forced i ∧ root i = y) →
      ∑ i ∈ v, Real.exp (coverNumber r₀ (old i)) * env i ≤ ηr)
    (flagged : ∀ y (v : Finset I), (∀ i ∈ v, forced i ∧ y ∈ old i) →
      ∑ i ∈ v, Real.exp (coverNumber r₀ (old i)) * env i ≤ ηf)
    (ha : 0 ≤ α) (hr : 1 ≤ r) (dc : 1 ≤ b) (cmp : Resolves V.projection A₀ Q₀)
    (inputs : scaledInputs V T w r b B' AF AG) (defect : weightedDefect V T w r b q D W E)
    (graph : localData U xf xf B') (fine : localData U zj xf AF) (coarse : localData U zj yg AG)
    (seed : localData U (Sum.elim xf yg) zj W) (err : localData U zj zj E)
    (args : localArguments U xf Pplus J₀ Pc Pminus P)
    (arg : ArgumentBounds Pplus J₀ Pc Pminus P rp rm sj p)
    (pc : ∀ u, Pc.read u = 1 - P.read u)
    (cap : r^3 ≤ h) (hη : 0 ≤ ηr+ηf) (j : ℕ)
    (sub : (2*(b₀:ℝ)+1)^4 * hitCost l b₀ (M+600) j ((δ+1)+1) (ηr+ηf) ≤ 1)
    (posR : 0 < R) (plateau : R < R₁) (strict : R₁ < 2*R) (hp : 0 ≤ μ)
    (delay : 2*ac*Kc*Fintype.card χ +
      4*(μ + Real.log ((2*(b₀:ℝ)+1)^4 * ((l^4*4:ℕ) : ℝ))) ≤ ac*R^2)
    (mo : MeasuredOwners V1 chart ratio score) (ma : ∀ i, Measurable (fun u => a u i)) :
    let s := openFactor rp rm sj p b
    let z := squareFactor rp rm sj p b
    let cost := pairFactor rp rm sj p b
    let cut := ⌈2*Real.log (r^2)⌉₊
    widthCost s z 1 cost ≤ r^3 →
    ∃ N, Resolves V.projection V.compressed N ∧
      ∃ L : physicalLayers α (s/r^3) z V N Pplus.read J₀.read Pminus.read P.read,
        guardedSeries (β := β) (Q := Q) (ratio := ratio) (score := score)
          (Kc := Kc) (Dc := Dc) (ac := ac) (R := R) (S := S) (k := k)
          (x := x) (c := c) (t := t) (h := h)
          G1 V1 coord pre key a origin old links blocked b₀ r₀ M j δ (ηr+ηf) μ R₁ cut U xf yg L := by
  intro s z cost cut small
  have pr := zero_lt_one.trans_le hr
  have nb := zero_le_one.trans dc
  have prp := arg.pos
  have prm := arg.neg
  have jp := arg.spin
  have ppj := arg.proj
  have hs : 0 ≤ s := by unfold s openFactor; positivity
  have hd : 0 ≤ cost := by unfold cost pairFactor; positivity
  have per := at_anchor root old forced r₀ n env nn base regular flagged (width_nn pr hs hd z)
    (width_small pr _ _ _ small)
  have pay := on_chart root old forced r₀ n env nn base regular flagged (width_nn pr hs hd z)
    (width_small pr _ _ _ small) (weighted (d := n) h a) hc
  refine Exists.elim (both_rows ha hr dc cmp inputs defect graph fine coarse seed err args arg pc) ?_
  intro N sol
  have inv := sol.1
  refine Exists.elim sol.2 ?_
  intro L rows
  have op := rows.1
  have paired := rows.2.1
  have bd := rows.2.2

  refine ⟨N,inv,L,?_⟩
  unfold guardedSeries
  intro E₀ Ao Cp keys X Z targetRead
  have walk1 : routes U X Z Ao := fun i j => op.walks (E₀ i) j
  have walk2 : routes U X X Cp := fun i j => paired.walks (E₀ i) (E₀ j)
  refine Exists.elim (assign Ao Cp cut ha radius (by simpa using reserve) fit walk1 walk2) ?_
  intro Jp gp
  have oa : Ao.cap (s/r^3) := fun i => L.op (E₀ i)
  have cp : Cp.cap (cost*r^2) := restrict_cap L.paired E₀.toEmbedding bd.1
  have sq : squareRows Cp.price z := restrict_square L.paired E₀.toEmbedding L.sq
  have site (i : I) (j : Fin (n i)) : anchor (X (keys i j)) ∈ old i := by
    change anchor (slotSite xf (E₀ (numbered E₀ ((key i).trans (inherited f)) j))) ∈ old i
    rw [target]
    exact occ i j
  refine ⟨Jp,gp,roster_countable Ao Cp cut keys ha pr cap hs oa cp z,?_⟩
  have budget := full_price root old (weighted (d := n) h a) (width_nn pr hs hd z) pay
  have eq (y : Finset (SignedSlot g)) (u : chart) :
      (∑' v : series (PhysicalKeys.roster Ao Cp cut keys (s/r^3) z h),
        ordered Ao Cp cut keys (weighted (d := n) h a) v.2 u y) =
      ∑' i : ℕ, (h:ℂ)^y.card * intrinsic V N Pplus.read J₀.read Pminus.read P.read u y
        (seriesTerm (inputLists key) (a u) i) :=
    (restored_exp L E₀ key cut a ha pr cap hs hd (choose_cut pr) bd.1 u y (budget u)).tsum_eq.symm
  exact site_reading G1 V1 coord pre o data Ao Cp cut keys (weighted (d := n) h a)
    origin root old links blocked targetRead gp ha pp pr cap hs hd (choose_cut pr) oa cp sq
    mo (fun i j => op.meas (E₀ i) j) (fun i j => paired.meas (E₀ i) (E₀ j))
    (fun i => (ma i).const_mul _) env nn hc fits pos fineRange hη base site per j sub
    posR plateau strict hp delay eq

end
end XuGap.Guarded
#print axioms XuGap.Guarded.guarded_gas
