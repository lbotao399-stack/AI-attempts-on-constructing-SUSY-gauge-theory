import MeshFrost
import YM.CF.Continuum.Block

/-! # Compensation costs per fine site of each retained cell -/
set_option autoImplicit false
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.CF.Vale YM.CF.Vale.Grace YM.Push.SectorMeasure
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder

/-- The old ridge histories already pay for the needed direction of the offset. -/
theorem mesh_paid_chain (v : ℕ → ℂ) (ρ : ℕ → ℝ) (i : ℕ)
    (hρ : ∀ j < i, 0 < ρ j)
    (hp : ∀ j < i, ‖Complex.exp (v (j+1))‖ * ρ j ≤ ‖Complex.exp (v j)‖) :
    (v i).re - (v 0).re ≤ ∑ j ∈ Finset.range i, -Real.log (ρ j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := hp i (Nat.lt_succ_self _)
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_log (hρ i (Nat.lt_succ_self _)),
      ← Real.exp_add, Real.exp_le_exp] at h
    rw [Finset.sum_range_succ]
    linarith only [h, ih (fun j hj => hρ j (by omega)) (fun j hj => hp j (by omega))]

abbrev meshSites (s : Side) : ℝ := ((More s).val : ℝ) ^ 4

/-- Summing per-site charges loses no extra factor of the depth. -/
theorem mesh_site_sum (m B L : Side) (i : ℕ) (c : ℕ → ℝ) {A : ℝ}
    (hc : ∀ j < i, c j ≤ A * ((L.val : ℝ) ^ 4 - 1)) :
    (∑ j ∈ Finset.range i, c j * meshSites (cell m B L j)) ≤
      A * (meshSites (cell m B L i) - meshSites (cell m B L 0)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : meshSites (cell m B L (i+1)) =
        meshSites (cell m B L i) * (L.val : ℝ) ^ 4 := by
      unfold meshSites
      rw [kint m B L i, Nat.cast_mul, mul_pow]
    rw [Finset.sum_range_succ, h]
    refine (add_le_add (ih (fun j hj => hc j (by omega)))
      (mul_le_mul_of_nonneg_right (hc i (Nat.lt_succ_self _))
        (show 0 ≤ meshSites (cell m B L i) by unfold meshSites; positivity))).trans_eq ?_
    ring

/-- The last argument is definitionally the perSite projection of a Parcel.
This statement does not depend on the implementation of the shooting solve. -/
theorem mesh_price_per_site {m B L : Side} {i k : ℕ} (hi : i ≤ k)
    (G : ∀ j, GramM (cell m B L j)) (x : ℝ) (C : ℝ → ℝ)
    (h : ∀ j < k, |(G j).v.re - (G (j+1)).v.re| ≤
      C (hat L x j) * meshSites (cell m B L j)) :
    (G i).v.re - (G 0).v.re ≤
      ∑ j ∈ Finset.range i, C (hat L x j) * meshSites (cell m B L j) :=
  price_chain (fun j => (G j).v) (fun j => C (hat L x j) * meshSites (cell m B L j))
    i (fun j hj => h j (hj.trans_le hi))

def meshCash (C : Hom.Credit) : ℝ := max (max C.F C.U) C.B
variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {m N B : Side} {U : Grasp V.U B δ} {W : GivenX V U}
    {J : Robes N V W} {q : Chi} {k i : ℕ}
local notation "Ω" => cell m B R.L

/-- The explicit per-site upper cost depends only on the fixed credit, the
reference inverse coupling, the cutoff radius and the interaction bound. -/
def meshSiteCost (V : Grace K R L) (C : Hom.Credit) (x t a : ℝ) : ℝ :=
  2*x * (|K.top.paths| * t^3 + |K.top.paths| * t^4) + V.W.bar*t^2 +
    (4*meshCash C + (3*a)*2^4 + 12*3*6*meshCash C)/16

def meshBound (V : Grace K R L) (C : Hom.Credit) (m B : Side)
    (x : ℝ) (c : ℝ → ℝ) (i : ℕ) : ℝ :=
  Real.exp ((∑ j ∈ Finset.range i, c (hat R.L x j) * meshSites (cell m B R.L j)) +
    meshSiteCost V C (hat R.L x i) (Pressure.temp (hat R.L x i)) (meshSmallness R.L x i) *
      meshSites (cell m B R.L i))

/-- These are the fields of the finite history used in the estimate.
The identities stop at the horizon of the history. -/
structure MeshCosts (H : MeshPath J q m k) (G : ∀ j, GramM (Ω j))
    (x h : ℝ) (c : ℝ → ℝ) (n : ℕ) where
  month : Month x 1 6 2 n V W
  Q : ∀ i, Sweep (Ω i) → Prop
  height : 1 ≤ h
  slot : ∀ i ≤ k, H.v i = denZ (G i) U (H.S i)
  buoy : ∀ i ≤ k, IncX (Q i) (G i).F (G i).p h (meshSmallness R.L x i)
  tone : ∀ i ≤ k, (G i).slip = 0
  nite : ∀ i ≤ k, Dark (Q i) (G i).K (G i).p h (meshSmallness R.L x i)
  width : ∀ i ≤ k, month.a i = (G i).p
  path : ∀ i ≤ k, V.L.path (k-i) = (G i).path
  taste : ∀ i ≤ k, H.X.Q i = (G i).J
  fund : ∀ i ≤ k, K.top.clip = (G i).funds
  sift : ∀ i ≤ k, matchedX (hat R.L x i) (G i).beta
  perSite : ∀ i < k, |(G i).v.re - (G (i+1)).v.re| ≤ c (hat R.L x i) * meshSites (Ω i)

variable {x h : ℝ} {c : ℝ → ℝ} {n : ℕ}

theorem mesh_per_site_bound {H : MeshPath J q m k} {G : ∀ j, GramM (Ω j)}
    (D : MeshCosts H G x h c n) (hi : i ≤ k) (y : Orbit (Ω i)) :
    ‖Complex.exp (-(G 0).v) • H.v i y‖ ≤ meshBound V W.C m B x c i := by
  have h₁ := mesh_frost_bound (i:=i) (x:=x) H G (D.slot i hi)
    (fun j => c (hat R.L x j) * meshSites (Ω j)) (fun j hj => D.perSite j (hj.trans_le hi))
    D.month D.height (D.buoy i hi) (D.tone i hi) (D.nite i hi) (D.width i hi)
    (D.path i hi) (D.taste i hi) (D.fund i hi) (D.sift i hi) y
  refine h₁.trans_eq ?_
  unfold meshBound
  rw [Window.flagBill_eq]
  congr 1
  unfold Graph.taxY meshSiteCost meshSites meshCash
  simp only [More,PNat.mul_coe,PNat.val_ofNat]
  push_cast
  ring

theorem mesh_uniform_bound (period : ℕ → Side) (depth : ℕ → ℕ)
    (hd : Tendsto depth atTop atTop) (H : ∀ p j, MeshPath J q (period p) (depth j))
    (G : ∀ p, ℕ → ∀ i, GramM (cell (period p) B R.L i))
    (D : ∀ p j, MeshCosts (H p j) (G p j) x h c n) :
    ∀ p i, ∀ᶠ j in atTop, ∀ᵐ u ∂city _,
      ‖Complex.exp (-(G p j 0).v) • (H p j).v i u‖ ≤ meshBound V W.C (period p) B x c i := by
  intro p i
  filter_upwards [hd.eventually (eventually_ge_atTop i)] with j hj
  exact ae_of_all _ (mesh_per_site_bound (D p j) hj)

end
end Paper.Occupied
